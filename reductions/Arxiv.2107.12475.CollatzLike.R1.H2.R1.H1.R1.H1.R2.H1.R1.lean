import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- Reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1
-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1 along four orthogonal directions:

1. Bounded range extension (10000000 < n <= 20920706406 = 2 * 3 ^ 21) for the 224 surviving
   residue classes modulo 1062882 (H1).
2. Infinite 3-adic valuation families around n = 2 (1 <= w <= 1594000) and n = 8
   (1 <= w <= 1594000) with v >= 9 (H2): for every n > 20920706406, any 3-free part
   w <= 1594000 around 2 or 8 forces v >= 9 since 8 + 2 * 3 ^ 8 * 1594000 < 20920706406.
3. Second-order unified shifted 3-adic valuation lifting up to 120 ternary digits above the
   valuation around both n = 2 (for v2 >= 1, width min (2 * v2 + 1) 120) and n = 8 (for v8 >= 5,
   width min (2 * v8 + 1) 120), together with a deepened 48-digit low filter.
4. Depth-36 Archimedean Cantor-set upper-digit obstruction: for n > 20920706406, avoiding digit 2
   forces both the top 36 ternary digits and the geometric-series gap
   2 * (2 ^ n % 3 ^ (m - 35)) < 3 ^ (m - 35).

The 224 residue classes mod 1062882 are partitioned into two disjoint 112-class halves H3
(containing 2 and 8) and H4 (excluding 2 and 8).
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-- Bounded range (10000000 < n <= 20920706406) in the 224 surviving residue classes mod 1062882. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000000 < n → n ≤ 20920706406 →
    n % 1062882 ∈ ([2,8,186,332,992,1260,1644,1878,2454,2456,3336,3464,3482,5246,6560,6830,6876,7362,7686,8034,8120,8664,8682,8966,39368,39390,39492,39606,40826,41042,41064,41066,41298,41372,41568,42270,42302,42614,43112,43404,43904,44732,44930,45810,45926,46070,46086,46190,46196,46712,47430,47886,78756,78758,78804,78972,78974,79506,79724,79776,79778,79922,80192,80214,80376,80378,80432,80576,80664,80934,81312,81636,82298,82478,82808,83270,83978,83988,84620,85038,85058,85236,85308,85556,85608,85824,85868,86102,86418,86420,86910,87414,87866,118100,118106,118430,118572,118826,119090,119144,119358,119576,120282,120548,120584,120678,121562,121580,121898,122174,122204,122474,123200,123344,123986,124478,124964,125414,125936,126132,126548,126618,126762,127032,157466,158336,158492,158924,158946,159140,159162,159164,159410,160712,160778,161846,162002,162170,162398,163028,163298,163422,163692,163770,163968,164040,164168,164288,164810,164826,165302,165426,165498,165642,165914,166376,196854,196956,197070,197304,197858,197876,198090,198290,198474,198476,198528,198530,198674,198776,199014,199016,199032,199160,200396,200906,201212,201368,201536,202434,202718,202848,203274,203654,203706,203966,204200,204516,204518,204792,205494,205512,205658,205764,205766,236268,236756,236924,236970,237240,237242,237674,237840,238382,238526,238646,238652,238682,239132,239996,240272,240302,240428,240572,241298,241800,241944,242084,242214,242576,243062,243288,243512,244034] : List ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Infinite 3-adic valuation families around 2 and 8 (1 <= w <= 1594000) with v >= 9. -/
def H2 : Prop :=
  (∀ v w : ℕ, 9 ≤ v → 1 ≤ w → w ≤ 1594000 → w % 3 ≠ 0 →
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w)))) ∧
  (∀ v w : ℕ, 9 ≤ v → 1 ≤ w → w ≤ 1594000 → w % 3 ≠ 0 →
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))))

/-- Open half 1 (112 classes mod 1062882 containing 2 and 8), n > 20920706406, w2 > 1594000, w8 > 1594000, 48-digit low filter, second-order 120-digit shifted valuation filters around 2 and 8, depth-36 Cantor gap. -/
def H3 : Prop :=
  ∀ n : ℕ, 20920706406 < n →
    n % 1062882 ∈ ([2,8,186,332,992,1260,1644,1878,2454,2456,3336,3464,3482,5246,6560,6830,6876,7362,7686,8034,8120,8664,8682,8966,39368,39390,39492,39606,40826,41042,41064,41066,41298,41372,41568,42270,42302,42614,43112,43404,43904,44732,44930,45810,45926,46070,46086,46190,46196,46712,47430,47886,78756,78758,78804,78972,78974,79506,79724,79776,79778,79922,80192,80214,80376,80378,80432,80576,80664,80934,81312,81636,82298,82478,82808,83270,83978,83988,84620,85038,85058,85236,85308,85556,85608,85824,85868,86102,86418,86420,86910,87414,87866,118100,118106,118430,118572,118826,119090,119144,119358,119576,120282,120548,120584,120678,121562,121580,121898,122174,122204,122474] : List ℕ) →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    1594000 < w2 →
    1594000 < w8 →
    (∀ i < 48, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (1 ≤ v2 → ∀ i < min (2 * v2 + 1) 120,
      (609351618462866137993606445585064867237271889375207477239 * w2 +
       3 ^ (v2 + 1) * 961580236976229999880452953485759711994578827108184605146 * w2 ^ 2) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < min (2 * v8 + 1) 120,
      (1261287283420377412914036097742445668824412741718405308875 * w8 +
       3 ^ (v8 + 1) * 442784969388058838300874819762050216782873598636877111710 * w8 ^ 2) / 3 ^ i % 3 ≠ 2) →
    (∀ i < 36, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 35)) / 3 ^ i % 3 ≠ 2) →
    2 * (2 ^ n % 3 ^ (Nat.log 3 (2 ^ n) - 35)) < 3 ^ (Nat.log 3 (2 ^ n) - 35) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Open half 2 (112 classes mod 1062882 excluding 2 and 8), n > 20920706406, w2 > 1594000, w8 > 1594000, 48-digit low filter, second-order 120-digit shifted valuation filters around 2 and 8, depth-36 Cantor gap. -/
def H4 : Prop :=
  ∀ n : ℕ, 20920706406 < n →
    n % 1062882 ∈ ([123200,123344,123986,124478,124964,125414,125936,126132,126548,126618,126762,127032,157466,158336,158492,158924,158946,159140,159162,159164,159410,160712,160778,161846,162002,162170,162398,163028,163298,163422,163692,163770,163968,164040,164168,164288,164810,164826,165302,165426,165498,165642,165914,166376,196854,196956,197070,197304,197858,197876,198090,198290,198474,198476,198528,198530,198674,198776,199014,199016,199032,199160,200396,200906,201212,201368,201536,202434,202718,202848,203274,203654,203706,203966,204200,204516,204518,204792,205494,205512,205658,205764,205766,236268,236756,236924,236970,237240,237242,237674,237840,238382,238526,238646,238652,238682,239132,239996,240272,240302,240428,240572,241298,241800,241944,242084,242214,242576,243062,243288,243512,244034] : List ℕ) →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    1594000 < w2 →
    1594000 < w8 →
    (∀ i < 48, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (1 ≤ v2 → ∀ i < min (2 * v2 + 1) 120,
      (609351618462866137993606445585064867237271889375207477239 * w2 +
       3 ^ (v2 + 1) * 961580236976229999880452953485759711994578827108184605146 * w2 ^ 2) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < min (2 * v8 + 1) 120,
      (1261287283420377412914036097742445668824412741718405308875 * w8 +
       3 ^ (v8 + 1) * 442784969388058838300874819762050216782873598636877111710 * w8 ^ 2) / 3 ^ i % 3 ≠ 2) →
    (∀ i < 36, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 35)) / 3 ^ i % 3 ≠ 2) →
    2 * (2 ^ n % 3 ^ (Nat.log 3 (2 ^ n) - 35)) < 3 ^ (Nat.log 3 (2 ^ n) - 35) →
    2 ∈ Nat.digits 3 (2 ^ n)

section Helpers

theorem digitTwo {m i : ℕ} (h : m / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 m :=
  OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2.mem_digits h

theorem digitModPow (x k i : ℕ) (hi : i < k) :
    x / 3 ^ i % 3 = (x % 3 ^ k) / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3 ^ k),
    Nat.mod_mod_of_dvd x hd]

theorem threeFreeNotDiv3 {j : ℕ} (hj : j ≠ 0) :
    (j / 3 ^ padicValNat 3 j) % 3 ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
  have hfac : 3 ^ padicValNat 3 j * (j / 3 ^ padicValNat 3 j) = j :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hnd : ¬ 3 ^ (padicValNat 3 j + 1) ∣ j := pow_succ_padicValNat_not_dvd hj
  apply hnd
  refine ⟨t, ?_⟩
  rw [pow_succ, mul_assoc, ← ht, hfac]

private def Q1List : List ℕ := [2,8,186,332,992,1260,1644,1878,2454,2456,3336,3464,3482,5246,6560,6830,6876,7362,7686,8034,8120,8664,8682,8966,39368,39390,39492,39606,40826,41042,41064,41066,41298,41372,41568,42270,42302,42614,43112,43404,43904,44732,44930,45810,45926,46070,46086,46190,46196,46712,47430,47886,78756,78758,78804,78972,78974,79506,79724,79776,79778,79922,80192,80214,80376,80378,80432,80576,80664,80934,81312,81636,82298,82478,82808,83270,83978,83988,84620,85038,85058,85236,85308,85556,85608,85824,85868,86102,86418,86420,86910,87414,87866,118100,118106,118430,118572,118826,119090,119144,119358,119576,120282,120548,120584,120678,121562,121580,121898,122174,122204,122474,123200,123344,123986,124478,124964,125414,125936,126132,126548,126618,126762,127032,157466,158336,158492,158924,158946,159140,159162,159164,159410,160712,160778,161846,162002,162170,162398,163028,163298,163422,163692,163770,163968,164040,164168,164288,164810,164826,165302,165426,165498,165642,165914,166376,196854,196956,197070,197304,197858,197876,198090,198290,198474,198476,198528,198530,198674,198776,199014,199016,199032,199160,200396,200906,201212,201368,201536,202434,202718,202848,203274,203654,203706,203966,204200,204516,204518,204792,205494,205512,205658,205764,205766,236268,236756,236924,236970,237240,237242,237674,237840,238382,238526,238646,238652,238682,239132,239996,240272,240302,240428,240572,241298,241800,241944,242084,242214,242576,243062,243288,243512,244034]
private def Q1AList : List ℕ := [2,8,186,332,992,1260,1644,1878,2454,2456,3336,3464,3482,5246,6560,6830,6876,7362,7686,8034,8120,8664,8682,8966,39368,39390,39492,39606,40826,41042,41064,41066,41298,41372,41568,42270,42302,42614,43112,43404,43904,44732,44930,45810,45926,46070,46086,46190,46196,46712,47430,47886,78756,78758,78804,78972,78974,79506,79724,79776,79778,79922,80192,80214,80376,80378,80432,80576,80664,80934,81312,81636,82298,82478,82808,83270,83978,83988,84620,85038,85058,85236,85308,85556,85608,85824,85868,86102,86418,86420,86910,87414,87866,118100,118106,118430,118572,118826,119090,119144,119358,119576,120282,120548,120584,120678,121562,121580,121898,122174,122204,122474]
private def Q1BList : List ℕ := [123200,123344,123986,124478,124964,125414,125936,126132,126548,126618,126762,127032,157466,158336,158492,158924,158946,159140,159162,159164,159410,160712,160778,161846,162002,162170,162398,163028,163298,163422,163692,163770,163968,164040,164168,164288,164810,164826,165302,165426,165498,165642,165914,166376,196854,196956,197070,197304,197858,197876,198090,198290,198474,198476,198528,198530,198674,198776,199014,199016,199032,199160,200396,200906,201212,201368,201536,202434,202718,202848,203274,203654,203706,203966,204200,204516,204518,204792,205494,205512,205658,205764,205766,236268,236756,236924,236970,237240,237242,237674,237840,238382,238526,238646,238652,238682,239132,239996,240272,240302,240428,240572,241298,241800,241944,242084,242214,242576,243062,243288,243512,244034]

theorem val_ge_nine_of_bound {s v w n : ℕ} (hs : s ≤ 8) (hw : w ≤ 1594000)
    (hgt : 20920706406 < n) (hdec : s + 2 * (3 ^ v * w) = n) : 9 ≤ v := by
  by_contra hv
  have hpow : 3 ^ v ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  have h38 : 3 ^ 8 = 6561 := by norm_num
  have hmul : 3 ^ v * w ≤ 6561 * 1594000 := Nat.mul_le_mul (h38 ▸ hpow) hw
  omega

private def unitStep (v u : ℕ) : ℕ :=
  u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3

private def reducedUnit : ℕ → ℕ
  | 0 => 1
  | v + 1 => unitStep v (reducedUnit v) % 3 ^ 120

private theorem fourPowStep (v u : ℕ) :
    (1 + 3 ^ (v + 1) * u) ^ 3 = 1 + 3 ^ (v + 2) * unitStep v u := by
  unfold unitStep
  rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
  simp only [pow_succ]
  ring

private theorem fourPowUnit (v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ reducedUnit v [MOD 3 ^ 120] := by
  induction v with
  | zero => exact ⟨1, by norm_num, Nat.ModEq.refl _⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow, fourPowStep]
    · have hstep : unitStep v u ≡ unitStep v (reducedUnit v) [MOD 3 ^ 120] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

private theorem reducedUnitModStable (k v0 : ℕ) (hk : k ≤ 120) (hv0 : k ≤ v0 + 1) :
    ∀ v : ℕ, v0 ≤ v → reducedUnit v ≡ reducedUnit v0 [MOD 3 ^ k] := by
  intro v hv
  induction v with
  | zero =>
    have h0 : v0 = 0 := by omega
    rw [h0]
  | succ v ih =>
    by_cases heq : v + 1 = v0
    · rw [heq]
    have hv' : v0 ≤ v := by omega
    have hstep : reducedUnit (v + 1) ≡ unitStep v (reducedUnit v) [MOD 3 ^ k] :=
      (Nat.mod_modEq (unitStep v (reducedUnit v)) (3 ^ 120)).of_dvd (Nat.pow_dvd_pow 3 hk)
    have h1 : 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 (by omega : k ≤ v + 1))).mul
          (Nat.ModEq.refl ((reducedUnit v) ^ 2))
    have h2 : 3 ^ (2 * v + 1) * (reducedUnit v) ^ 3 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 (by omega : k ≤ 2 * v + 1))).mul
          (Nat.ModEq.refl ((reducedUnit v) ^ 3))
    have hu : unitStep v (reducedUnit v) ≡ reducedUnit v [MOD 3 ^ k] := by
      unfold unitStep
      simpa only [add_zero] using ((Nat.ModEq.refl (reducedUnit v)).add h1).add h2
    exact (hstep.trans hu).trans (ih hv')

private theorem modEq_mul_left_mod (c a b m : ℕ) (h : a ≡ b [MOD m]) :
    c * a ≡ c * b [MOD c * m] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  congr 1

private theorem reducedUnit2ndStep (v k : ℕ) (hk120 : k ≤ 120) (hkv : k ≤ 2 * v + 1) :
    2 * reducedUnit (v + 1) + 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡
      2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2 [MOD 3 ^ k] := by
  by_cases h1 : k ≤ v + 1
  · have hu : reducedUnit (v + 1) ≡ reducedUnit v [MOD 3 ^ k] :=
      reducedUnitModStable k v hk120 h1 (v + 1) (by omega)
    have hz1 : 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 h1)).mul (Nat.ModEq.refl _)
    have hz2 : 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 (by omega : k ≤ v + 2))).mul
          (Nat.ModEq.refl _)
    have hlhs : 2 * reducedUnit (v + 1) + 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡
        2 * reducedUnit v [MOD 3 ^ k] := by
      simpa only [add_zero] using ((Nat.ModEq.refl 2).mul hu).add hz1
    have hrhs : 2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2 ≡
        2 * reducedUnit v [MOD 3 ^ k] := by
      simpa only [add_zero] using (Nat.ModEq.refl (2 * reducedUnit v)).add hz2
    exact hlhs.trans hrhs.symm
  · have hv120 : v + 1 ≤ 120 := by omega
    have hu_mod : reducedUnit (v + 1) ≡ reducedUnit v [MOD 3 ^ (v + 1)] :=
      reducedUnitModStable (v + 1) v hv120 le_rfl (v + 1) (by omega)
    have hsq_mod : (reducedUnit (v + 1)) ^ 2 ≡ (reducedUnit v) ^ 2 [MOD 3 ^ (v + 1)] :=
      hu_mod.pow 2
    have hmul_sq : 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2 ≡
        3 ^ (v + 2) * (reducedUnit v) ^ 2 [MOD 3 ^ (v + 2) * 3 ^ (v + 1)] :=
      modEq_mul_left_mod (3 ^ (v + 2)) _ _ _ hsq_mod
    have hmul_sq_k : 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2 ≡
        3 ^ (v + 2) * (reducedUnit v) ^ 2 [MOD 3 ^ k] := by
      rw [← pow_add] at hmul_sq
      exact hmul_sq.of_dvd (Nat.pow_dvd_pow 3 (by omega))
    have hrhs : 2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2 ≡
        2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit v) ^ 2 [MOD 3 ^ k] :=
      (Nat.ModEq.refl _).add hmul_sq_k
    have hstep : reducedUnit (v + 1) ≡ unitStep v (reducedUnit v) [MOD 3 ^ k] :=
      (Nat.mod_modEq (unitStep v (reducedUnit v)) (3 ^ 120)).of_dvd (Nat.pow_dvd_pow 3 hk120)
    have hlhs1 : 2 * reducedUnit (v + 1) + 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡
        2 * unitStep v (reducedUnit v) + 3 ^ (v + 1) * (reducedUnit v) ^ 2 [MOD 3 ^ k] :=
      ((Nat.ModEq.refl 2).mul hstep).add (Nat.ModEq.refl _)
    have halg : 2 * unitStep v (reducedUnit v) + 3 ^ (v + 1) * (reducedUnit v) ^ 2 =
        (2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit v) ^ 2) +
          3 ^ (2 * v + 1) * (2 * (reducedUnit v) ^ 3) := by
      unfold unitStep
      rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
      ring
    have hz3 : 3 ^ (2 * v + 1) * (2 * (reducedUnit v) ^ 3) ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 hkv)).mul (Nat.ModEq.refl _)
    have hlhs2 : 2 * unitStep v (reducedUnit v) + 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡
        2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit v) ^ 2 [MOD 3 ^ k] := by
      rw [halg]
      simpa only [add_zero] using (Nat.ModEq.refl _).add hz3
    exact (hlhs1.trans hlhs2).trans hrhs.symm

private theorem reducedUnit2ndRel (k v0 : ℕ) (hk120 : k ≤ 120) (hkv0 : k ≤ 2 * v0 + 1) :
    ∀ v : ℕ, v0 ≤ v →
      2 * reducedUnit v + 3 ^ (v0 + 1) * (reducedUnit v0) ^ 2 ≡
        2 * reducedUnit v0 + 3 ^ (v + 1) * (reducedUnit v) ^ 2 [MOD 3 ^ k] := by
  intro v hv
  induction v with
  | zero =>
    have h0 : v0 = 0 := by omega
    rw [h0]
  | succ v ih =>
    by_cases heq : v + 1 = v0
    · rw [heq]
    have hv' : v0 ≤ v := by omega
    have hih := ih hv'
    have hst := reducedUnit2ndStep v k hk120 (by omega)
    have hsum := hst.add hih
    have hrew1 : (2 * reducedUnit (v + 1) + 3 ^ (v + 1) * (reducedUnit v) ^ 2) +
        (2 * reducedUnit v + 3 ^ (v0 + 1) * (reducedUnit v0) ^ 2) =
        (2 * reducedUnit (v + 1) + 3 ^ (v0 + 1) * (reducedUnit v0) ^ 2) +
          (2 * reducedUnit v + 3 ^ (v + 1) * (reducedUnit v) ^ 2) := by ring
    have hrew2 : (2 * reducedUnit v + 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2) +
        (2 * reducedUnit v0 + 3 ^ (v + 1) * (reducedUnit v) ^ 2) =
        (2 * reducedUnit v0 + 3 ^ (v + 2) * (reducedUnit (v + 1)) ^ 2) +
          (2 * reducedUnit v + 3 ^ (v + 1) * (reducedUnit v) ^ 2) := by ring
    rw [hrew1, hrew2] at hsum
    exact Nat.ModEq.add_right_cancel' (2 * reducedUnit v + 3 ^ (v + 1) * (reducedUnit v) ^ 2) hsum

private theorem reducedUnitSqShift (v k : ℕ) (hk120 : k ≤ 120) (hkv : k ≤ 2 * v + 1) :
    3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡ 3 ^ (v + 1) * (reducedUnit 119) ^ 2 [MOD 3 ^ k] := by
  by_cases h1 : k ≤ v + 1
  · have hz1 : 3 ^ (v + 1) * (reducedUnit v) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 h1)).mul (Nat.ModEq.refl _)
    have hz2 : 3 ^ (v + 1) * (reducedUnit 119) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 h1)).mul (Nat.ModEq.refl _)
    exact hz1.trans hz2.symm
  · have hv119 : v ≤ 119 := by omega
    have hu : reducedUnit 119 ≡ reducedUnit v [MOD 3 ^ (v + 1)] :=
      reducedUnitModStable (v + 1) v (by omega) le_rfl 119 hv119
    have hsq : (reducedUnit v) ^ 2 ≡ (reducedUnit 119) ^ 2 [MOD 3 ^ (v + 1)] :=
      (hu.symm).pow 2
    have hmul := modEq_mul_left_mod (3 ^ (v + 1)) _ _ _ hsq
    rw [← pow_add] at hmul
    exact hmul.of_dvd (Nat.pow_dvd_pow 3 (by omega))

private theorem reducedUnit2nd (v k : ℕ) (hk120 : k ≤ 120) (hkv : k ≤ 2 * v + 1) :
    2 * reducedUnit v ≡
      2 * reducedUnit 119 + 3 ^ (v + 1) * (reducedUnit 119) ^ 2 [MOD 3 ^ k] := by
  by_cases hv : v ≤ 119
  · have hrel := reducedUnit2ndRel k v hk120 hkv 119 hv
    have hz : 3 ^ (119 + 1) * (reducedUnit 119) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 hk120)).mul (Nat.ModEq.refl _)
    have h1 : 2 * reducedUnit v ≡
        2 * reducedUnit 119 + 3 ^ (v + 1) * (reducedUnit v) ^ 2 [MOD 3 ^ k] := by
      have h2 : 2 * reducedUnit v + 3 ^ (119 + 1) * (reducedUnit 119) ^ 2 ≡
          2 * reducedUnit v [MOD 3 ^ k] := by
        simpa only [add_zero] using (Nat.ModEq.refl _).add hz
      exact h2.symm.trans hrel.symm
    exact h1.trans ((Nat.ModEq.refl _).add (reducedUnitSqShift v k hk120 hkv))
  · have hkv1 : k ≤ v + 1 := by omega
    have hu : reducedUnit v ≡ reducedUnit 119 [MOD 3 ^ k] :=
      reducedUnitModStable k 119 hk120 (by omega) v (by omega)
    have hz : 3 ^ (v + 1) * (reducedUnit 119) ^ 2 ≡ 0 [MOD 3 ^ k] := by
      simpa only [zero_mul] using
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 hkv1)).mul (Nat.ModEq.refl _)
    have h1 : 2 * reducedUnit 119 + 3 ^ (v + 1) * (reducedUnit 119) ^ 2 ≡
        2 * reducedUnit 119 [MOD 3 ^ k] := by
      simpa only [add_zero] using (Nat.ModEq.refl _).add hz
    exact ((Nat.ModEq.refl 2).mul hu).trans h1.symm

private theorem oneAddPow2 (a : ℕ) :
    ∀ w : ℕ, ∃ d, (1 + a) ^ w = 1 + a * w + a ^ 2 * Nat.choose w 2 + a ^ 3 * d
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨d, hd⟩ := oneAddPow2 a w
    refine ⟨Nat.choose w 2 + d + a * d, ?_⟩
    rw [pow_succ, hd, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

private theorem two_mul_choose_two_add : ∀ w : ℕ, 2 * Nat.choose w 2 + w = w ^ 2
  | 0 => by simp
  | w + 1 => by
    have ih := two_mul_choose_two_add w
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem shiftedValDigit2nd (m1 v w k c d i : ℕ)
    (hm : 2 * m1 < 3 ^ (v + 1)) (hk : k ≤ 2 * v + 1) (hk120 : k ≤ 120) (hi : i < k)
    (hc : (2 * m1 * reducedUnit 119) % 3 ^ 120 = c % 3 ^ 120)
    (hd : (m1 * (reducedUnit 119) ^ 2) % 3 ^ 120 = d % 3 ^ 120)
    (hdigit : (c * w + 3 ^ (v + 1) * d * w ^ 2) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 ((2 * m1) * 4 ^ (3 ^ v * w)) := by
  obtain ⟨u, hu, hum120⟩ := fourPowUnit v
  have hum : u ≡ reducedUnit v [MOD 3 ^ k] := hum120.of_dvd (Nat.pow_dvd_pow 3 hk120)
  let a : ℕ := 3 ^ (v + 1)
  obtain ⟨e, he⟩ := oneAddPow2 (a * u) w
  let t : ℕ :=
    m1 * (2 * u) * w + a * m1 * u ^ 2 * (2 * Nat.choose w 2) + a ^ 2 * (2 * m1 * u ^ 3 * e)
  have hpow : (2 * m1) * 4 ^ (3 ^ v * w) = 2 * m1 + a * t := by
    rw [pow_mul, hu, show 3 ^ (v + 1) = a from rfl, he]
    dsimp only [t]
    ring
  have hq : ((2 * m1) * 4 ^ (3 ^ v * w)) / a = t := by
    rw [hpow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add]
  have h2u : 2 * u ≡ 2 * reducedUnit 119 + a * (reducedUnit 119) ^ 2 [MOD 3 ^ k] :=
    ((Nat.ModEq.refl 2).mul hum).trans (reducedUnit2nd v k hk120 hk)
  have hau2 : a * u ^ 2 ≡ a * (reducedUnit 119) ^ 2 [MOD 3 ^ k] := by
    have h1 : a * u ^ 2 ≡ a * (reducedUnit v) ^ 2 [MOD 3 ^ k] :=
      (Nat.ModEq.refl a).mul (hum.pow 2)
    exact h1.trans (reducedUnitSqShift v k hk120 hk)
  have ha2_dvd : 3 ^ k ∣ a ^ 2 := by
    dsimp only [a]
    rw [← pow_mul]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hz : a ^ 2 * (2 * m1 * u ^ 3 * e) ≡ 0 [MOD 3 ^ k] := by
    simpa only [zero_mul] using
      (Nat.modEq_zero_iff_dvd.mpr ha2_dvd).mul (Nat.ModEq.refl _)
  have ht1 : t ≡ m1 * (2 * reducedUnit 119 + a * (reducedUnit 119) ^ 2) * w +
      a * (reducedUnit 119) ^ 2 * (m1 * (2 * Nat.choose w 2)) [MOD 3 ^ k] := by
    dsimp only [t]
    have hp1 : m1 * (2 * u) * w ≡
        m1 * (2 * reducedUnit 119 + a * (reducedUnit 119) ^ 2) * w [MOD 3 ^ k] :=
      ((Nat.ModEq.refl m1).mul h2u).mul (Nat.ModEq.refl w)
    have hp2 : a * m1 * u ^ 2 * (2 * Nat.choose w 2) ≡
        a * (reducedUnit 119) ^ 2 * (m1 * (2 * Nat.choose w 2)) [MOD 3 ^ k] := by
      have hrew : a * m1 * u ^ 2 * (2 * Nat.choose w 2) =
          (a * u ^ 2) * (m1 * (2 * Nat.choose w 2)) := by ring
      rw [hrew]
      exact hau2.mul (Nat.ModEq.refl _)
    simpa only [add_zero] using (hp1.add hp2).add hz
  have hcombine : m1 * (2 * reducedUnit 119 + a * (reducedUnit 119) ^ 2) * w +
      a * (reducedUnit 119) ^ 2 * (m1 * (2 * Nat.choose w 2)) =
      (2 * m1 * reducedUnit 119) * w + a * (m1 * (reducedUnit 119) ^ 2) * w ^ 2 := by
    have hch := two_mul_choose_two_add w
    calc
      m1 * (2 * reducedUnit 119 + a * (reducedUnit 119) ^ 2) * w +
          a * (reducedUnit 119) ^ 2 * (m1 * (2 * Nat.choose w 2))
        = (2 * m1 * reducedUnit 119) * w +
          a * (m1 * (reducedUnit 119) ^ 2) * (2 * Nat.choose w 2 + w) := by ring
      _ = (2 * m1 * reducedUnit 119) * w + a * (m1 * (reducedUnit 119) ^ 2) * w ^ 2 := by
          rw [hch]
  have hck : 2 * m1 * reducedUnit 119 ≡ c [MOD 3 ^ k] :=
    (show 2 * m1 * reducedUnit 119 ≡ c [MOD 3 ^ 120] from hc).of_dvd (Nat.pow_dvd_pow 3 hk120)
  have hdk : m1 * (reducedUnit 119) ^ 2 ≡ d [MOD 3 ^ k] :=
    (show m1 * (reducedUnit 119) ^ 2 ≡ d [MOD 3 ^ 120] from hd).of_dvd (Nat.pow_dvd_pow 3 hk120)
  have ht2 : t ≡ c * w + a * d * w ^ 2 [MOD 3 ^ k] := by
    rw [hcombine] at ht1
    exact ht1.trans
      ((hck.mul (Nat.ModEq.refl w)).add (((Nat.ModEq.refl a).mul hdk).mul (Nat.ModEq.refl (w ^ 2))))
  apply digitTwo (i := v + 1 + i)
  rw [pow_add, ← Nat.div_div_eq_div_mul, hq, digitModPow t k i hi, ht2,
    ← digitModPow (c * w + a * d * w ^ 2) k i hi]
  exact hdigit

private def u119Val : ℕ :=
  601590479594324337101696568773667476742186879228264645910

private theorem reducedUnit_119_eq : reducedUnit 119 = u119Val := by
  unfold u119Val; decide +kernel

private theorem coeffC2Mod120 :
    (2 * 2 * reducedUnit 119) % 3 ^ 120 =
      609351618462866137993606445585064867237271889375207477239 % 3 ^ 120 := by
  rw [reducedUnit_119_eq]; unfold u119Val; decide +kernel

private theorem coeffD2Mod120 :
    (2 * (reducedUnit 119) ^ 2) % 3 ^ 120 =
      961580236976229999880452953485759711994578827108184605146 % 3 ^ 120 := by
  rw [reducedUnit_119_eq]; unfold u119Val; decide +kernel

private theorem coeffC8Mod120 :
    (2 * 128 * reducedUnit 119) % 3 ^ 120 =
      1261287283420377412914036097742445668824412741718405308875 % 3 ^ 120 := by
  rw [reducedUnit_119_eq]; unfold u119Val; decide +kernel

private theorem coeffD8Mod120 :
    (128 * (reducedUnit 119) ^ 2) % 3 ^ 120 =
      442784969388058838300874819762050216782873598636877111710 % 3 ^ 120 := by
  rw [reducedUnit_119_eq]; unfold u119Val; decide +kernel

theorem valDigit2_2nd_le120 (v w i : ℕ) (hv : 1 ≤ v) (hi : i < min (2 * v + 1) 120)
    (hdigit : (609351618462866137993606445585064867237271889375207477239 * w +
      3 ^ (v + 1) * 961580236976229999880452953485759711994578827108184605146 * w ^ 2) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (2 + 2 * (3 ^ v * w))) := by
  have hi_v : i < 2 * v + 1 := lt_of_lt_of_le hi (min_le_left _ _)
  have hi_120 : i < 120 := lt_of_lt_of_le hi (min_le_right _ _)
  have hpow : 2 ^ (2 + 2 * (3 ^ v * w)) = (2 * 2) * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 2 * 2 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 2 * 2 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  exact shiftedValDigit2nd 2 v w (i + 1)
    609351618462866137993606445585064867237271889375207477239
    961580236976229999880452953485759711994578827108184605146
    i hm (by omega) (by omega) (by omega) coeffC2Mod120 coeffD2Mod120 hdigit

theorem valDigit8_2nd_le120 (v w i : ℕ) (hv : 5 ≤ v) (hi : i < min (2 * v + 1) 120)
    (hdigit : (1261287283420377412914036097742445668824412741718405308875 * w +
      3 ^ (v + 1) * 442784969388058838300874819762050216782873598636877111710 * w ^ 2) / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (8 + 2 * (3 ^ v * w))) := by
  have hi_v : i < 2 * v + 1 := lt_of_lt_of_le hi (min_le_left _ _)
  have hi_120 : i < 120 := lt_of_lt_of_le hi (min_le_right _ _)
  have hpow : 2 ^ (8 + 2 * (3 ^ v * w)) = (2 * 128) * 4 ^ (3 ^ v * w) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 2 * 128 by norm_num, show (2 : ℕ) ^ 2 = 4 from rfl]
  rw [hpow]
  have hm : 2 * 128 < 3 ^ (v + 1) :=
    lt_of_lt_of_le (by decide : 2 * 128 < 3 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
  exact shiftedValDigit2nd 128 v w (i + 1)
    1261287283420377412914036097742445668824412741718405308875
    442784969388058838300874819762050216782873598636877111710
    i hm (by omega) (by omega) (by omega) coeffC8Mod120 coeffD8Mod120 hdigit

private lemma digits_split_no_two :
    ∀ t N : ℕ, 2 ∉ Nat.digits 3 N →
      2 ∉ Nat.digits 3 (N / 3 ^ t) ∧ 2 ∉ Nat.digits 3 (N % 3 ^ t)
  | 0, N, h => ⟨by simpa using h, by rw [pow_zero, Nat.mod_one, Nat.digits_zero]; simp⟩
  | t + 1, N, h => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Nat.digits_def' (by norm_num) hN] at h
      have hmod : N % 3 ≠ 2 := fun heq => h (List.mem_cons.mpr (Or.inl heq.symm))
      have hdiv : 2 ∉ Nat.digits 3 (N / 3) := fun hmem => h (List.mem_cons.mpr (Or.inr hmem))
      obtain ⟨ih1, ih2⟩ := digits_split_no_two t (N / 3) hdiv
      constructor
      · rwa [pow_succ', ← Nat.div_div_eq_div_mul]
      · set R := N % 3 ^ (t + 1)
        rcases Nat.eq_zero_or_pos R with hR0 | hRpos
        · simp [hR0]
        · rw [Nat.digits_def' (by norm_num) hRpos]
          have hRmod : R % 3 = N % 3 := by
            dsimp only [R]
            exact Nat.mod_mod_of_dvd N (dvd_pow_self 3 (Nat.succ_ne_zero t))
          have hRdiv : R / 3 = (N / 3) % 3 ^ t := by
            dsimp only [R]
            rw [pow_succ', Nat.mod_mul_right_div_self]
          rw [hRmod, hRdiv]
          intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact hmod h1.symm
          · exact ih2 h2

private lemma sum_no_two_lt : ∀ t r : ℕ, r < 3 ^ t → 2 ∉ Nat.digits 3 r → 2 * r < 3 ^ t
  | 0, r, hr, _ => by omega
  | t + 1, r, hr, hno => by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · positivity
    · rw [Nat.digits_def' (by norm_num) hrpos] at hno
      have hmod : r % 3 ≠ 2 := fun heq => hno (List.mem_cons.mpr (Or.inl heq.symm))
      have hdiv : 2 ∉ Nat.digits 3 (r / 3) := fun hmem => hno (List.mem_cons.mpr (Or.inr hmem))
      have hlt : r / 3 < 3 ^ t := by
        rw [pow_succ'] at hr
        omega
      have ih := sum_no_two_lt t (r / 3) hlt hdiv
      have hmod_le : r % 3 ≤ 1 := by omega
      rw [pow_succ']
      omega

private lemma q1_even_all : (Q1List.all fun c => c % 2 == 0) = true := by
  decide +kernel

private lemma q1_split_eq : Q1List = Q1AList ++ Q1BList := by
  rfl

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro hSmall hFam hA hB n h10M hQ1 _htop6
  by_cases hle : n ≤ 20920706406
  · exact hSmall n h10M hle hQ1
  have hgt : 20920706406 < n := Nat.lt_of_not_le hle
  have hq1_even : (n % 1062882) % 2 = 0 := by
    have h := List.all_eq_true.mp q1_even_all (n % 1062882) hQ1
    exact beq_iff_eq.mp h
  have heven : n % 2 = 0 := by omega
  let j2 : ℕ := (n - 2) / 2
  let v2 : ℕ := padicValNat 3 j2
  let w2 : ℕ := j2 / 3 ^ v2
  have hj2pos : j2 ≠ 0 := by dsimp only [j2]; omega
  have hfac2 : 3 ^ v2 * w2 = j2 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec2 : 2 + 2 * (3 ^ v2 * w2) = n := by rw [hfac2]; dsimp only [j2]; omega
  have hw2_pos : 1 ≤ w2 := by
    by_contra h0
    have hw0 : w2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hw0, mul_zero] at hfac2
    exact hj2pos hfac2.symm
  have hw2_3 : w2 % 3 ≠ 0 := threeFreeNotDiv3 hj2pos
  by_cases hw2 : w2 ≤ 1594000
  · have hv2 : 9 ≤ v2 := val_ge_nine_of_bound (s := 2) (by decide) hw2 hgt hdec2
    rw [← hdec2]
    exact hFam.1 v2 w2 hv2 hw2_pos hw2 hw2_3
  let j8 : ℕ := (n - 8) / 2
  let v8 : ℕ := padicValNat 3 j8
  let w8 : ℕ := j8 / 3 ^ v8
  have hj8pos : j8 ≠ 0 := by dsimp only [j8]; omega
  have hfac8 : 3 ^ v8 * w8 = j8 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec8 : 8 + 2 * (3 ^ v8 * w8) = n := by rw [hfac8]; dsimp only [j8]; omega
  have hw8_pos : 1 ≤ w8 := by
    by_contra h0
    have hw0 : w8 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hw0, mul_zero] at hfac8
    exact hj8pos hfac8.symm
  have hw8_3 : w8 % 3 ≠ 0 := threeFreeNotDiv3 hj8pos
  by_cases hw8 : w8 ≤ 1594000
  · have hv8 : 9 ≤ v8 := val_ge_nine_of_bound (s := 8) (by decide) hw8 hgt hdec8
    rw [← hdec8]
    exact hFam.2 v8 w8 hv8 hw8_pos hw8 hw8_3
  by_contra hno
  have htail48 (i : ℕ) (_ : i < 48) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have hv2_120 (hv : 1 ≤ v2) (i : ℕ) (hi : i < min (2 * v2 + 1) 120)
      (hd : (609351618462866137993606445585064867237271889375207477239 * w2 +
        3 ^ (v2 + 1) * 961580236976229999880452953485759711994578827108184605146 * w2 ^ 2) / 3 ^ i % 3 = 2) :
      False := by
    apply hno; rw [← hdec2]; exact valDigit2_2nd_le120 v2 w2 i hv hi hd
  have hv8_120 (hv : 5 ≤ v8) (i : ℕ) (hi : i < min (2 * v8 + 1) 120)
      (hd : (1261287283420377412914036097742445668824412741718405308875 * w8 +
        3 ^ (v8 + 1) * 442784969388058838300874819762050216782873598636877111710 * w8 ^ 2) / 3 ^ i % 3 = 2) :
      False := by
    apply hno; rw [← hdec8]; exact valDigit8_2nd_le120 v8 w8 i hv hi hd
  have htop36 (i : ℕ) (_ : i < 36)
      (hi : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 35)) / 3 ^ i % 3 = 2) : False := by
    apply hno
    apply digitTwo (i := (Nat.log 3 (2 ^ n) - 35) + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi
  have hgap36 : 2 * (2 ^ n % 3 ^ (Nat.log 3 (2 ^ n) - 35)) < 3 ^ (Nat.log 3 (2 ^ n) - 35) := by
    have hrem_no : 2 ∉ Nat.digits 3 (2 ^ n % 3 ^ (Nat.log 3 (2 ^ n) - 35)) :=
      (digits_split_no_two (Nat.log 3 (2 ^ n) - 35) (2 ^ n) hno).2
    exact sum_no_two_lt _ _ (Nat.mod_lt _ (by positivity)) hrem_no
  have hsplit : n % 1062882 ∈ Q1AList ∨ n % 1062882 ∈ Q1BList := by
    have hmem : n % 1062882 ∈ Q1List := hQ1
    rw [q1_split_eq, List.mem_append] at hmem
    exact hmem
  rcases hsplit with hmemL | hmemR
  · exact hno (hA n hgt hmemL (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail48 hv2_120 hv8_120 htop36 hgap36)
  · exact hno (hB n hgt hmemR (Nat.lt_of_not_ge hw2) (Nat.lt_of_not_ge hw8)
      htail48 hv2_120 hv8_120 htop36 hgap36)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1
