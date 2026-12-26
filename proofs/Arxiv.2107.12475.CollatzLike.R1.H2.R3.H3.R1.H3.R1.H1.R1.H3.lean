import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H1.R1.H3.
Covers classes [62, 72, 74, 78] mod 162 in (9565938, 86093442] via 256 depth-6 subtrees.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H3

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

private theorem t_41372 : sub11 41372 := by unfold sub11; decide +kernel
private theorem t_80738 : sub11 80738 := by unfold sub11; decide +kernel
private theorem t_28250 : sub11 28250 := by unfold sub11; decide +kernel
private theorem t_67616 : sub11 67616 := by unfold sub11; decide +kernel
private theorem t_6380 : sub11 6380 := by unfold sub11; decide +kernel
private theorem t_85112 : sub11 85112 := by unfold sub11; decide +kernel
private theorem t_71990 : sub11 71990 := by unfold sub11; decide +kernel
private theorem t_111356 : sub11 111356 := by unfold sub11; decide +kernel
private theorem t_3464 : sub11 3464 := by unfold sub11; decide +kernel
private theorem t_82196 : sub11 82196 := by unfold sub11; decide +kernel
private theorem t_16586 : sub11 16586 := by unfold sub11; decide +kernel
private theorem t_95318 : sub11 95318 := by unfold sub11; decide +kernel
private theorem t_7838 : sub11 7838 := by unfold sub11; decide +kernel
private theorem t_47204 : sub11 47204 := by unfold sub11; decide +kernel
private theorem t_20960 : sub11 20960 := by unfold sub11; decide +kernel
private theorem t_60326 : sub11 60326 := by unfold sub11; decide +kernel
private theorem t_6866 : sub11 6866 := by unfold sub11; decide +kernel
private theorem t_85598 : sub11 85598 := by unfold sub11; decide +kernel
private theorem t_19988 : sub11 19988 := by unfold sub11; decide +kernel
private theorem t_98720 : sub11 98720 := by unfold sub11; decide +kernel
private theorem t_11240 : sub11 11240 := by unfold sub11; decide +kernel
private theorem t_50606 : sub11 50606 := by unfold sub11; decide +kernel
private theorem t_24362 : sub11 24362 := by unfold sub11; decide +kernel
private theorem t_63728 : sub11 63728 := by unfold sub11; decide +kernel
private theorem t_21446 : sub11 21446 := by unfold sub11; decide +kernel
private theorem t_60812 : sub11 60812 := by unfold sub11; decide +kernel
private theorem t_34568 : sub11 34568 := by unfold sub11; decide +kernel
private theorem t_73934 : sub11 73934 := by unfold sub11; decide +kernel
private theorem t_65186 : sub11 65186 := by unfold sub11; decide +kernel
private theorem t_104552 : sub11 104552 := by unfold sub11; decide +kernel
private theorem t_78308 : sub11 78308 := by unfold sub11; decide +kernel
private theorem t_117674 : sub11 117674 := by unfold sub11; decide +kernel
private theorem t_13508 : sub11 13508 := by unfold sub11; decide +kernel
private theorem t_52874 : sub11 52874 := by unfold sub11; decide +kernel
private theorem t_26630 : sub11 26630 := by unfold sub11; decide +kernel
private theorem t_65996 : sub11 65996 := by unfold sub11; decide +kernel
private theorem t_9134 : sub11 9134 := by unfold sub11; decide +kernel
private theorem t_87866 : sub11 87866 := by unfold sub11; decide +kernel
private theorem t_22256 : sub11 22256 := by unfold sub11; decide +kernel
private theorem t_100988 : sub11 100988 := by unfold sub11; decide +kernel
private theorem t_1844 : sub11 1844 := by unfold sub11; decide +kernel
private theorem t_80576 : sub11 80576 := by unfold sub11; decide +kernel
private theorem t_67454 : sub11 67454 := by unfold sub11; decide +kernel
private theorem t_106820 : sub11 106820 := by unfold sub11; decide +kernel
private theorem t_23714 : sub11 23714 := by unfold sub11; decide +kernel
private theorem t_63080 : sub11 63080 := by unfold sub11; decide +kernel
private theorem t_36836 : sub11 36836 := by unfold sub11; decide +kernel
private theorem t_76202 : sub11 76202 := by unfold sub11; decide +kernel
private theorem t_40238 : sub11 40238 := by unfold sub11; decide +kernel
private theorem t_79604 : sub11 79604 := by unfold sub11; decide +kernel
private theorem t_27116 : sub11 27116 := by unfold sub11; decide +kernel
private theorem t_66482 : sub11 66482 := by unfold sub11; decide +kernel
private theorem t_5246 : sub11 5246 := by unfold sub11; decide +kernel
private theorem t_83978 : sub11 83978 := by unfold sub11; decide +kernel
private theorem t_70856 : sub11 70856 := by unfold sub11; decide +kernel
private theorem t_110222 : sub11 110222 := by unfold sub11; decide +kernel
private theorem t_2330 : sub11 2330 := by unfold sub11; decide +kernel
private theorem t_81062 : sub11 81062 := by unfold sub11; decide +kernel
private theorem t_15452 : sub11 15452 := by unfold sub11; decide +kernel
private theorem t_94184 : sub11 94184 := by unfold sub11; decide +kernel
private theorem t_6704 : sub11 6704 := by unfold sub11; decide +kernel
private theorem t_46070 : sub11 46070 := by unfold sub11; decide +kernel
private theorem t_19826 : sub11 19826 := by unfold sub11; decide +kernel
private theorem t_59192 : sub11 59192 := by unfold sub11; decide +kernel
private def R_62 : List ℕ := [41372, 80738, 28250, 67616, 6380, 85112, 71990, 111356, 3464, 82196, 16586, 95318, 7838, 47204, 20960, 60326, 6866, 85598, 19988, 98720, 11240, 50606, 24362, 63728, 21446, 60812, 34568, 73934, 65186, 104552, 78308, 117674, 13508, 52874, 26630, 65996, 9134, 87866, 22256, 100988, 1844, 80576, 67454, 106820, 23714, 63080, 36836, 76202, 40238, 79604, 27116, 66482, 5246, 83978, 70856, 110222, 2330, 81062, 15452, 94184, 6704, 46070, 19826, 59192]
private theorem lift_62 : treeOk (fun r _ => decide (r ∈ R_62)) 6 243 162 s5 62 (powTwoMod M 8 62) = true := by unfold R_62; decide +kernel
private theorem all_62 : ∀ r ∈ R_62, sub11 r := mem_cons_ok t_41372 (mem_cons_ok t_80738 (mem_cons_ok t_28250 (mem_cons_ok t_67616 (mem_cons_ok t_6380 (mem_cons_ok t_85112 (mem_cons_ok t_71990 (mem_cons_ok t_111356 (mem_cons_ok t_3464 (mem_cons_ok t_82196 (mem_cons_ok t_16586 (mem_cons_ok t_95318 (mem_cons_ok t_7838 (mem_cons_ok t_47204 (mem_cons_ok t_20960 (mem_cons_ok t_60326 (mem_cons_ok t_6866 (mem_cons_ok t_85598 (mem_cons_ok t_19988 (mem_cons_ok t_98720 (mem_cons_ok t_11240 (mem_cons_ok t_50606 (mem_cons_ok t_24362 (mem_cons_ok t_63728 (mem_cons_ok t_21446 (mem_cons_ok t_60812 (mem_cons_ok t_34568 (mem_cons_ok t_73934 (mem_cons_ok t_65186 (mem_cons_ok t_104552 (mem_cons_ok t_78308 (mem_cons_ok t_117674 (mem_cons_ok t_13508 (mem_cons_ok t_52874 (mem_cons_ok t_26630 (mem_cons_ok t_65996 (mem_cons_ok t_9134 (mem_cons_ok t_87866 (mem_cons_ok t_22256 (mem_cons_ok t_100988 (mem_cons_ok t_1844 (mem_cons_ok t_80576 (mem_cons_ok t_67454 (mem_cons_ok t_106820 (mem_cons_ok t_23714 (mem_cons_ok t_63080 (mem_cons_ok t_36836 (mem_cons_ok t_76202 (mem_cons_ok t_40238 (mem_cons_ok t_79604 (mem_cons_ok t_27116 (mem_cons_ok t_66482 (mem_cons_ok t_5246 (mem_cons_ok t_83978 (mem_cons_ok t_70856 (mem_cons_ok t_110222 (mem_cons_ok t_2330 (mem_cons_ok t_81062 (mem_cons_ok t_15452 (mem_cons_ok t_94184 (mem_cons_ok t_6704 (mem_cons_ok t_46070 (mem_cons_ok t_19826 (mem_cons_ok t_59192 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_72 : sub11 72 := by unfold sub11; decide +kernel
private theorem t_78804 : sub11 78804 := by unfold sub11; decide +kernel
private theorem t_13194 : sub11 13194 := by unfold sub11; decide +kernel
private theorem t_52560 : sub11 52560 := by unfold sub11; decide +kernel
private theorem t_56934 : sub11 56934 := by unfold sub11; decide +kernel
private theorem t_96300 : sub11 96300 := by unfold sub11; decide +kernel
private theorem t_30690 : sub11 30690 := by unfold sub11; decide +kernel
private theorem t_109422 : sub11 109422 := by unfold sub11; decide +kernel
private theorem t_7362 : sub11 7362 := by unfold sub11; decide +kernel
private theorem t_46728 : sub11 46728 := by unfold sub11; decide +kernel
private theorem t_59850 : sub11 59850 := by unfold sub11; decide +kernel
private theorem t_99216 : sub11 99216 := by unfold sub11; decide +kernel
private theorem t_24858 : sub11 24858 := by unfold sub11; decide +kernel
private theorem t_103590 : sub11 103590 := by unfold sub11; decide +kernel
private theorem t_37980 : sub11 37980 := by unfold sub11; decide +kernel
private theorem t_77346 : sub11 77346 := by unfold sub11; decide +kernel
private theorem t_1044 : sub11 1044 := by unfold sub11; decide +kernel
private theorem t_79776 : sub11 79776 := by unfold sub11; decide +kernel
private theorem t_14166 : sub11 14166 := by unfold sub11; decide +kernel
private theorem t_53532 : sub11 53532 := by unfold sub11; decide +kernel
private theorem t_22914 : sub11 22914 := by unfold sub11; decide +kernel
private theorem t_101646 : sub11 101646 := by unfold sub11; decide +kernel
private theorem t_36036 : sub11 36036 := by unfold sub11; decide +kernel
private theorem t_75402 : sub11 75402 := by unfold sub11; decide +kernel
private theorem t_54990 : sub11 54990 := by unfold sub11; decide +kernel
private theorem t_94356 : sub11 94356 := by unfold sub11; decide +kernel
private theorem t_28746 : sub11 28746 := by unfold sub11; decide +kernel
private theorem t_107478 : sub11 107478 := by unfold sub11; decide +kernel
private theorem t_6876 : sub11 6876 := by unfold sub11; decide +kernel
private theorem t_85608 : sub11 85608 := by unfold sub11; decide +kernel
private theorem t_33120 : sub11 33120 := by unfold sub11; decide +kernel
private theorem t_72486 : sub11 72486 := by unfold sub11; decide +kernel
private theorem t_14976 : sub11 14976 := by unfold sub11; decide +kernel
private theorem t_54342 : sub11 54342 := by unfold sub11; decide +kernel
private theorem t_67464 : sub11 67464 := by unfold sub11; decide +kernel
private theorem t_106830 : sub11 106830 := by unfold sub11; decide +kernel
private theorem t_45594 : sub11 45594 := by unfold sub11; decide +kernel
private theorem t_84960 : sub11 84960 := by unfold sub11; decide +kernel
private theorem t_32472 : sub11 32472 := by unfold sub11; decide +kernel
private theorem t_111204 : sub11 111204 := by unfold sub11; decide +kernel
private theorem t_7686 : sub11 7686 := by unfold sub11; decide +kernel
private theorem t_86418 : sub11 86418 := by unfold sub11; decide +kernel
private theorem t_20808 : sub11 20808 := by unfold sub11; decide +kernel
private theorem t_60174 : sub11 60174 := by unfold sub11; decide +kernel
private theorem t_64548 : sub11 64548 := by unfold sub11; decide +kernel
private theorem t_103914 : sub11 103914 := by unfold sub11; decide +kernel
private theorem t_38304 : sub11 38304 := by unfold sub11; decide +kernel
private theorem t_117036 : sub11 117036 := by unfold sub11; decide +kernel
private theorem t_44622 : sub11 44622 := by unfold sub11; decide +kernel
private theorem t_83988 : sub11 83988 := by unfold sub11; decide +kernel
private theorem t_31500 : sub11 31500 := by unfold sub11; decide +kernel
private theorem t_110232 : sub11 110232 := by unfold sub11; decide +kernel
private theorem t_9630 : sub11 9630 := by unfold sub11; decide +kernel
private theorem t_88362 : sub11 88362 := by unfold sub11; decide +kernel
private theorem t_22752 : sub11 22752 := by unfold sub11; decide +kernel
private theorem t_62118 : sub11 62118 := by unfold sub11; decide +kernel
private theorem t_16920 : sub11 16920 := by unfold sub11; decide +kernel
private theorem t_56286 : sub11 56286 := by unfold sub11; decide +kernel
private theorem t_69408 : sub11 69408 := by unfold sub11; decide +kernel
private theorem t_108774 : sub11 108774 := by unfold sub11; decide +kernel
private theorem t_12546 : sub11 12546 := by unfold sub11; decide +kernel
private theorem t_91278 : sub11 91278 := by unfold sub11; decide +kernel
private theorem t_38790 : sub11 38790 := by unfold sub11; decide +kernel
private theorem t_78156 : sub11 78156 := by unfold sub11; decide +kernel
private def R_72 : List ℕ := [72, 78804, 13194, 52560, 56934, 96300, 30690, 109422, 7362, 46728, 59850, 99216, 24858, 103590, 37980, 77346, 1044, 79776, 14166, 53532, 22914, 101646, 36036, 75402, 54990, 94356, 28746, 107478, 6876, 85608, 33120, 72486, 14976, 54342, 67464, 106830, 45594, 84960, 32472, 111204, 7686, 86418, 20808, 60174, 64548, 103914, 38304, 117036, 44622, 83988, 31500, 110232, 9630, 88362, 22752, 62118, 16920, 56286, 69408, 108774, 12546, 91278, 38790, 78156]
private theorem lift_72 : treeOk (fun r _ => decide (r ∈ R_72)) 6 243 162 s5 72 (powTwoMod M 8 72) = true := by unfold R_72; decide +kernel
private theorem all_72 : ∀ r ∈ R_72, sub11 r := mem_cons_ok t_72 (mem_cons_ok t_78804 (mem_cons_ok t_13194 (mem_cons_ok t_52560 (mem_cons_ok t_56934 (mem_cons_ok t_96300 (mem_cons_ok t_30690 (mem_cons_ok t_109422 (mem_cons_ok t_7362 (mem_cons_ok t_46728 (mem_cons_ok t_59850 (mem_cons_ok t_99216 (mem_cons_ok t_24858 (mem_cons_ok t_103590 (mem_cons_ok t_37980 (mem_cons_ok t_77346 (mem_cons_ok t_1044 (mem_cons_ok t_79776 (mem_cons_ok t_14166 (mem_cons_ok t_53532 (mem_cons_ok t_22914 (mem_cons_ok t_101646 (mem_cons_ok t_36036 (mem_cons_ok t_75402 (mem_cons_ok t_54990 (mem_cons_ok t_94356 (mem_cons_ok t_28746 (mem_cons_ok t_107478 (mem_cons_ok t_6876 (mem_cons_ok t_85608 (mem_cons_ok t_33120 (mem_cons_ok t_72486 (mem_cons_ok t_14976 (mem_cons_ok t_54342 (mem_cons_ok t_67464 (mem_cons_ok t_106830 (mem_cons_ok t_45594 (mem_cons_ok t_84960 (mem_cons_ok t_32472 (mem_cons_ok t_111204 (mem_cons_ok t_7686 (mem_cons_ok t_86418 (mem_cons_ok t_20808 (mem_cons_ok t_60174 (mem_cons_ok t_64548 (mem_cons_ok t_103914 (mem_cons_ok t_38304 (mem_cons_ok t_117036 (mem_cons_ok t_44622 (mem_cons_ok t_83988 (mem_cons_ok t_31500 (mem_cons_ok t_110232 (mem_cons_ok t_9630 (mem_cons_ok t_88362 (mem_cons_ok t_22752 (mem_cons_ok t_62118 (mem_cons_ok t_16920 (mem_cons_ok t_56286 (mem_cons_ok t_69408 (mem_cons_ok t_108774 (mem_cons_ok t_12546 (mem_cons_ok t_91278 (mem_cons_ok t_38790 (mem_cons_ok t_78156 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_560 : sub11 560 := by unfold sub11; decide +kernel
private theorem t_79292 : sub11 79292 := by unfold sub11; decide +kernel
private theorem t_66170 : sub11 66170 := by unfold sub11; decide +kernel
private theorem t_105536 : sub11 105536 := by unfold sub11; decide +kernel
private theorem t_44300 : sub11 44300 := by unfold sub11; decide +kernel
private theorem t_83666 : sub11 83666 := by unfold sub11; decide +kernel
private theorem t_31178 : sub11 31178 := by unfold sub11; decide +kernel
private theorem t_70544 : sub11 70544 := by unfold sub11; decide +kernel
private theorem t_54506 : sub11 54506 := by unfold sub11; decide +kernel
private theorem t_93872 : sub11 93872 := by unfold sub11; decide +kernel
private theorem t_67628 : sub11 67628 := by unfold sub11; decide +kernel
private theorem t_106994 : sub11 106994 := by unfold sub11; decide +kernel
private theorem t_19514 : sub11 19514 := by unfold sub11; decide +kernel
private theorem t_58880 : sub11 58880 := by unfold sub11; decide +kernel
private theorem t_32636 : sub11 32636 := by unfold sub11; decide +kernel
private theorem t_72002 : sub11 72002 := by unfold sub11; decide +kernel
private theorem t_1046 : sub11 1046 := by unfold sub11; decide +kernel
private theorem t_79778 : sub11 79778 := by unfold sub11; decide +kernel
private theorem t_66656 : sub11 66656 := by unfold sub11; decide +kernel
private theorem t_106022 : sub11 106022 := by unfold sub11; decide +kernel
private theorem t_22916 : sub11 22916 := by unfold sub11; decide +kernel
private theorem t_101648 : sub11 101648 := by unfold sub11; decide +kernel
private theorem t_36038 : sub11 36038 := by unfold sub11; decide +kernel
private theorem t_114770 : sub11 114770 := by unfold sub11; decide +kernel
private theorem t_54992 : sub11 54992 := by unfold sub11; decide +kernel
private theorem t_94358 : sub11 94358 := by unfold sub11; decide +kernel
private theorem t_68114 : sub11 68114 := by unfold sub11; decide +kernel
private theorem t_107480 : sub11 107480 := by unfold sub11; decide +kernel
private theorem t_11252 : sub11 11252 := by unfold sub11; decide +kernel
private theorem t_89984 : sub11 89984 := by unfold sub11; decide +kernel
private theorem t_24374 : sub11 24374 := by unfold sub11; decide +kernel
private theorem t_103106 : sub11 103106 := by unfold sub11; decide +kernel
private theorem t_14978 : sub11 14978 := by unfold sub11; decide +kernel
private theorem t_54344 : sub11 54344 := by unfold sub11; decide +kernel
private theorem t_28100 : sub11 28100 := by unfold sub11; decide +kernel
private theorem t_67466 : sub11 67466 := by unfold sub11; decide +kernel
private theorem t_19352 : sub11 19352 := by unfold sub11; decide +kernel
private theorem t_98084 : sub11 98084 := by unfold sub11; decide +kernel
private theorem t_32474 : sub11 32474 := by unfold sub11; decide +kernel
private theorem t_111206 : sub11 111206 := by unfold sub11; decide +kernel
private theorem t_3314 : sub11 3314 := by unfold sub11; decide +kernel
private theorem t_42680 : sub11 42680 := by unfold sub11; decide +kernel
private theorem t_16436 : sub11 16436 := by unfold sub11; decide +kernel
private theorem t_55802 : sub11 55802 := by unfold sub11; decide +kernel
private theorem t_7688 : sub11 7688 := by unfold sub11; decide +kernel
private theorem t_86420 : sub11 86420 := by unfold sub11; decide +kernel
private theorem t_20810 : sub11 20810 := by unfold sub11; decide +kernel
private theorem t_99542 : sub11 99542 := by unfold sub11; decide +kernel
private theorem t_15464 : sub11 15464 := by unfold sub11; decide +kernel
private theorem t_54830 : sub11 54830 := by unfold sub11; decide +kernel
private theorem t_28586 : sub11 28586 := by unfold sub11; decide +kernel
private theorem t_67952 : sub11 67952 := by unfold sub11; decide +kernel
private theorem t_50456 : sub11 50456 := by unfold sub11; decide +kernel
private theorem t_89822 : sub11 89822 := by unfold sub11; decide +kernel
private theorem t_63578 : sub11 63578 := by unfold sub11; decide +kernel
private theorem t_102944 : sub11 102944 := by unfold sub11; decide +kernel
private theorem t_3800 : sub11 3800 := by unfold sub11; decide +kernel
private theorem t_43166 : sub11 43166 := by unfold sub11; decide +kernel
private theorem t_16922 : sub11 16922 := by unfold sub11; decide +kernel
private theorem t_56288 : sub11 56288 := by unfold sub11; decide +kernel
private theorem t_51914 : sub11 51914 := by unfold sub11; decide +kernel
private theorem t_91280 : sub11 91280 := by unfold sub11; decide +kernel
private theorem t_38792 : sub11 38792 := by unfold sub11; decide +kernel
private theorem t_78158 : sub11 78158 := by unfold sub11; decide +kernel
private def R_74 : List ℕ := [560, 79292, 66170, 105536, 44300, 83666, 31178, 70544, 54506, 93872, 67628, 106994, 19514, 58880, 32636, 72002, 1046, 79778, 66656, 106022, 22916, 101648, 36038, 114770, 54992, 94358, 68114, 107480, 11252, 89984, 24374, 103106, 14978, 54344, 28100, 67466, 19352, 98084, 32474, 111206, 3314, 42680, 16436, 55802, 7688, 86420, 20810, 99542, 15464, 54830, 28586, 67952, 50456, 89822, 63578, 102944, 3800, 43166, 16922, 56288, 51914, 91280, 38792, 78158]
private theorem lift_74 : treeOk (fun r _ => decide (r ∈ R_74)) 6 243 162 s5 74 (powTwoMod M 8 74) = true := by unfold R_74; decide +kernel
private theorem all_74 : ∀ r ∈ R_74, sub11 r := mem_cons_ok t_560 (mem_cons_ok t_79292 (mem_cons_ok t_66170 (mem_cons_ok t_105536 (mem_cons_ok t_44300 (mem_cons_ok t_83666 (mem_cons_ok t_31178 (mem_cons_ok t_70544 (mem_cons_ok t_54506 (mem_cons_ok t_93872 (mem_cons_ok t_67628 (mem_cons_ok t_106994 (mem_cons_ok t_19514 (mem_cons_ok t_58880 (mem_cons_ok t_32636 (mem_cons_ok t_72002 (mem_cons_ok t_1046 (mem_cons_ok t_79778 (mem_cons_ok t_66656 (mem_cons_ok t_106022 (mem_cons_ok t_22916 (mem_cons_ok t_101648 (mem_cons_ok t_36038 (mem_cons_ok t_114770 (mem_cons_ok t_54992 (mem_cons_ok t_94358 (mem_cons_ok t_68114 (mem_cons_ok t_107480 (mem_cons_ok t_11252 (mem_cons_ok t_89984 (mem_cons_ok t_24374 (mem_cons_ok t_103106 (mem_cons_ok t_14978 (mem_cons_ok t_54344 (mem_cons_ok t_28100 (mem_cons_ok t_67466 (mem_cons_ok t_19352 (mem_cons_ok t_98084 (mem_cons_ok t_32474 (mem_cons_ok t_111206 (mem_cons_ok t_3314 (mem_cons_ok t_42680 (mem_cons_ok t_16436 (mem_cons_ok t_55802 (mem_cons_ok t_7688 (mem_cons_ok t_86420 (mem_cons_ok t_20810 (mem_cons_ok t_99542 (mem_cons_ok t_15464 (mem_cons_ok t_54830 (mem_cons_ok t_28586 (mem_cons_ok t_67952 (mem_cons_ok t_50456 (mem_cons_ok t_89822 (mem_cons_ok t_63578 (mem_cons_ok t_102944 (mem_cons_ok t_3800 (mem_cons_ok t_43166 (mem_cons_ok t_16922 (mem_cons_ok t_56288 (mem_cons_ok t_51914 (mem_cons_ok t_91280 (mem_cons_ok t_38792 (mem_cons_ok t_78158 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39606 : sub11 39606 := by unfold sub11; decide +kernel
private theorem t_78972 : sub11 78972 := by unfold sub11; decide +kernel
private theorem t_13362 : sub11 13362 := by unfold sub11; decide +kernel
private theorem t_92094 : sub11 92094 := by unfold sub11; decide +kernel
private theorem t_22110 : sub11 22110 := by unfold sub11; decide +kernel
private theorem t_100842 : sub11 100842 := by unfold sub11; decide +kernel
private theorem t_35232 : sub11 35232 := by unfold sub11; decide +kernel
private theorem t_74598 : sub11 74598 := by unfold sub11; decide +kernel
private theorem t_41064 : sub11 41064 := by unfold sub11; decide +kernel
private theorem t_80430 : sub11 80430 := by unfold sub11; decide +kernel
private theorem t_14820 : sub11 14820 := by unfold sub11; decide +kernel
private theorem t_93552 : sub11 93552 := by unfold sub11; decide +kernel
private theorem t_19194 : sub11 19194 := by unfold sub11; decide +kernel
private theorem t_97926 : sub11 97926 := by unfold sub11; decide +kernel
private theorem t_32316 : sub11 32316 := by unfold sub11; decide +kernel
private theorem t_71682 : sub11 71682 := by unfold sub11; decide +kernel
private theorem t_2184 : sub11 2184 := by unfold sub11; decide +kernel
private theorem t_80916 : sub11 80916 := by unfold sub11; decide +kernel
private theorem t_15306 : sub11 15306 := by unfold sub11; decide +kernel
private theorem t_54672 : sub11 54672 := by unfold sub11; decide +kernel
private theorem t_19680 : sub11 19680 := by unfold sub11; decide +kernel
private theorem t_59046 : sub11 59046 := by unfold sub11; decide +kernel
private theorem t_72168 : sub11 72168 := by unfold sub11; decide +kernel
private theorem t_111534 : sub11 111534 := by unfold sub11; decide +kernel
private theorem t_21138 : sub11 21138 := by unfold sub11; decide +kernel
private theorem t_60504 : sub11 60504 := by unfold sub11; decide +kernel
private theorem t_73626 : sub11 73626 := by unfold sub11; decide +kernel
private theorem t_112992 : sub11 112992 := by unfold sub11; decide +kernel
private theorem t_12390 : sub11 12390 := by unfold sub11; decide +kernel
private theorem t_51756 : sub11 51756 := by unfold sub11; decide +kernel
private theorem t_78000 : sub11 78000 := by unfold sub11; decide +kernel
private theorem t_117366 : sub11 117366 := by unfold sub11; decide +kernel
private theorem t_54834 : sub11 54834 := by unfold sub11; decide +kernel
private theorem t_94200 : sub11 94200 := by unfold sub11; decide +kernel
private theorem t_28590 : sub11 28590 := by unfold sub11; decide +kernel
private theorem t_107322 : sub11 107322 := by unfold sub11; decide +kernel
private theorem t_46086 : sub11 46086 := by unfold sub11; decide +kernel
private theorem t_85452 : sub11 85452 := by unfold sub11; decide +kernel
private theorem t_32964 : sub11 32964 := by unfold sub11; decide +kernel
private theorem t_111696 : sub11 111696 := by unfold sub11; decide +kernel
private theorem t_47544 : sub11 47544 := by unfold sub11; decide +kernel
private theorem t_86910 : sub11 86910 := by unfold sub11; decide +kernel
private theorem t_34422 : sub11 34422 := by unfold sub11; decide +kernel
private theorem t_113154 : sub11 113154 := by unfold sub11; decide +kernel
private theorem t_51918 : sub11 51918 := by unfold sub11; decide +kernel
private theorem t_91284 : sub11 91284 := by unfold sub11; decide +kernel
private theorem t_25674 : sub11 25674 := by unfold sub11; decide +kernel
private theorem t_104406 : sub11 104406 := by unfold sub11; decide +kernel
private theorem t_14496 : sub11 14496 := by unfold sub11; decide +kernel
private theorem t_93228 : sub11 93228 := by unfold sub11; decide +kernel
private theorem t_27618 : sub11 27618 := by unfold sub11; decide +kernel
private theorem t_66984 : sub11 66984 := by unfold sub11; decide +kernel
private theorem t_5748 : sub11 5748 := by unfold sub11; decide +kernel
private theorem t_84480 : sub11 84480 := by unfold sub11; decide +kernel
private theorem t_31992 : sub11 31992 := by unfold sub11; decide +kernel
private theorem t_71358 : sub11 71358 := by unfold sub11; decide +kernel
private theorem t_8664 : sub11 8664 := by unfold sub11; decide +kernel
private theorem t_87396 : sub11 87396 := by unfold sub11; decide +kernel
private theorem t_34908 : sub11 34908 := by unfold sub11; decide +kernel
private theorem t_74274 : sub11 74274 := by unfold sub11; decide +kernel
private theorem t_13038 : sub11 13038 := by unfold sub11; decide +kernel
private theorem t_91770 : sub11 91770 := by unfold sub11; decide +kernel
private theorem t_26160 : sub11 26160 := by unfold sub11; decide +kernel
private theorem t_65526 : sub11 65526 := by unfold sub11; decide +kernel
private def R_78 : List ℕ := [39606, 78972, 13362, 92094, 22110, 100842, 35232, 74598, 41064, 80430, 14820, 93552, 19194, 97926, 32316, 71682, 2184, 80916, 15306, 54672, 19680, 59046, 72168, 111534, 21138, 60504, 73626, 112992, 12390, 51756, 78000, 117366, 54834, 94200, 28590, 107322, 46086, 85452, 32964, 111696, 47544, 86910, 34422, 113154, 51918, 91284, 25674, 104406, 14496, 93228, 27618, 66984, 5748, 84480, 31992, 71358, 8664, 87396, 34908, 74274, 13038, 91770, 26160, 65526]
private theorem lift_78 : treeOk (fun r _ => decide (r ∈ R_78)) 6 243 162 s5 78 (powTwoMod M 8 78) = true := by unfold R_78; decide +kernel
private theorem all_78 : ∀ r ∈ R_78, sub11 r := mem_cons_ok t_39606 (mem_cons_ok t_78972 (mem_cons_ok t_13362 (mem_cons_ok t_92094 (mem_cons_ok t_22110 (mem_cons_ok t_100842 (mem_cons_ok t_35232 (mem_cons_ok t_74598 (mem_cons_ok t_41064 (mem_cons_ok t_80430 (mem_cons_ok t_14820 (mem_cons_ok t_93552 (mem_cons_ok t_19194 (mem_cons_ok t_97926 (mem_cons_ok t_32316 (mem_cons_ok t_71682 (mem_cons_ok t_2184 (mem_cons_ok t_80916 (mem_cons_ok t_15306 (mem_cons_ok t_54672 (mem_cons_ok t_19680 (mem_cons_ok t_59046 (mem_cons_ok t_72168 (mem_cons_ok t_111534 (mem_cons_ok t_21138 (mem_cons_ok t_60504 (mem_cons_ok t_73626 (mem_cons_ok t_112992 (mem_cons_ok t_12390 (mem_cons_ok t_51756 (mem_cons_ok t_78000 (mem_cons_ok t_117366 (mem_cons_ok t_54834 (mem_cons_ok t_94200 (mem_cons_ok t_28590 (mem_cons_ok t_107322 (mem_cons_ok t_46086 (mem_cons_ok t_85452 (mem_cons_ok t_32964 (mem_cons_ok t_111696 (mem_cons_ok t_47544 (mem_cons_ok t_86910 (mem_cons_ok t_34422 (mem_cons_ok t_113154 (mem_cons_ok t_51918 (mem_cons_ok t_91284 (mem_cons_ok t_25674 (mem_cons_ok t_104406 (mem_cons_ok t_14496 (mem_cons_ok t_93228 (mem_cons_ok t_27618 (mem_cons_ok t_66984 (mem_cons_ok t_5748 (mem_cons_ok t_84480 (mem_cons_ok t_31992 (mem_cons_ok t_71358 (mem_cons_ok t_8664 (mem_cons_ok t_87396 (mem_cons_ok t_34908 (mem_cons_ok t_74274 (mem_cons_ok t_13038 (mem_cons_ok t_91770 (mem_cons_ok t_26160 (mem_cons_ok t_65526 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H3 := by
  intro n hlo hhi hr
  by_cases heq : n = 86093442
  · exact heq ▸ endpoint_86093442
  have hlt : n < 86093442 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h62 | h72 | h74 | h78
  · exact row_sound 62 (by decide) R_62 lift_62 all_62 n h62 hlo hlt
  · exact row_sound 72 (by decide) R_72 lift_72 all_72 n h72 hlo hlt
  · exact row_sound 74 (by decide) R_74 lift_74 all_74 n h74 hlo hlt
  · exact row_sound 78 (by decide) R_78 lift_78 all_78 n h78 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H3.main
