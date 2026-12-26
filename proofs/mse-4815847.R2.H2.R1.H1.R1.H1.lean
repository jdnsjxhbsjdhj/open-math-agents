import OMAReductions.R_mse_4815847_R2_H2_R1_H1_R1
import Mathlib

-- Step mse-4815847.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mse-4815847.R2.H2.R1.H1.R1
-- Credit: @mattdax
-- H1 := ∀ N : ℕ, 5 ≤ N → N ≤ 305 → ∀ a b c : ℝ,     0 < a → b < 0 → 0 < a + b → a + 2 * b ≤ 0 →     (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →     OMA.S_mse_4815847.side a b c (2, 1) < 0 →     0 < OMA.S_mse_4815847.side a b c (N, N / 2) →     OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →     ∑ p ∈ (OMA.S_mse_4815847.entries N).filter         (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠       ∑ p ∈ (OMA.S_mse_4815847.entries N).filter         (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

/-!
A line of slope in (1,2] cuts each row in a prefix. On going back a row the
width falls by one or two, truncated at zero. This gives a relaxation of the
possible cuts by paths of widths. Pascal's formula bounds the mass of the
whole path by twice the final row weight. The recursion discards a path as
soon as its required mass is outside this interval. It carries the current
binomial coefficient and prefix sum to avoid recomputing rows.
-/

namespace ModeratePascal
open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2

private def reject : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, t => t != 0
  | r+1, m, c, w, t =>
    if m ≤ 1 then w != t
    else decide (t < w) || decide (2*w < t) ||
      let u := c*m/(r+1)
      let v := (w+u-c-1)/2
      reject r (m-1) u v (t-w) &&
      reject r (m-2) (u*(m-1)/(r+2-m)) (v-u) (t-w)

private def scan (N t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | d+1, m, c, w =>
    let c' := c*(N-m)/(m+1)
    (decide (m < N/2) || reject N m c w t) && scan N t d (m+1) c' (w+c')

private def test (N : ℕ) : Bool := scan N (2^N-N-1) (N-2) 0 1 0


/-- The line cuts each row in a prefix. For slopes between one and two,
the preceding prefix is obtained by subtracting one or two, truncated at zero. -/
private theorem geometry (N : ℕ) (hN : 5 ≤ N) (a b c : ℝ) (hb : b < 0)
    (h1 : 0 < a+b) (h2 : a+2*b ≤ 0) (hp : 0 < side a b c (N,N/2))
    (hn : side a b c (N,N-2) < 0) :
    ∃ f : ℕ → ℕ, N/2 ≤ f N ∧ f N < N-2 ∧ (∀ r : ℕ, f r ≤ r) ∧
      (∀ r : ℕ, f r = f (r+1)-1 ∨ f r = f (r+1)-2) ∧
      (∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), Nat.choose p.1 p.2) =
        ∑ r ∈ range (N+1), ∑ k ∈ Icc 1 (f r), Nat.choose r k := by
  let s (r : ℕ) := (Ioo 0 r).filter fun k => 0 < side a b c (r,k)
  let f (r : ℕ) := (s r).sup id
  have rowCut (r k : ℕ) :
      (0 < k ∧ k < r) ∧ 0 < side a b c (r,k) ↔ 0 < k ∧ k ≤ f r := by
    constructor
    · intro h
      have hk : k ∈ s r := mem_filter.mpr ⟨mem_Ioo.mpr h.1, h.2⟩
      exact ⟨h.1.1, Finset.le_sup (f := id) hk⟩
    · rintro ⟨hk, hle⟩
      obtain ⟨j, hj, hkj⟩ := (Finset.le_sup_iff (s := s r) (f := id)
        (show (⊥ : ℕ) < k from hk)).mp hle
      change k ≤ j at hkj
      obtain ⟨hj', hs⟩ := mem_filter.mp hj
      refine ⟨⟨hk, hkj.trans_lt (mem_Ioo.mp hj').2⟩, ?_⟩
      have hmul : b * (j : ℝ) ≤ b * k :=
        mul_le_mul_of_nonpos_left (by exact_mod_cast hkj) hb.le
      simp only [side] at hs ⊢
      linarith only [hmul, hs]
  refine ⟨f, ((rowCut N (N/2)).mp ⟨by omega, hp⟩).2, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_lt.mpr hn.le) ((rowCut N (N-2)).mpr ⟨by omega, h⟩).2
  · intro r
    exact Finset.sup_le_iff.mpr fun k hk => (mem_Ioo.mp (mem_filter.mp hk).1).2.le
  · intro r
    have hforward : f r ≤ f (r+1)-1 := by
      by_cases hr : 0 < f r
      · obtain ⟨⟨_, hlt⟩, hs⟩ := (rowCut r (f r)).mpr ⟨hr, le_rfl⟩
        have hnext : 0 < side a b c (r+1, f r+1) := by
          simp only [side, Nat.cast_add, Nat.cast_one] at hs ⊢
          linarith only [hs, h1]
        have := ((rowCut (r+1) (f r+1)).mp ⟨by omega, hnext⟩).2
        omega
      · omega
    have hbackward : f (r+1)-2 ≤ f r := by
      by_cases hr : 2 < f (r+1)
      · let k := f (r+1)-2
        obtain ⟨⟨_, hlt⟩, hs⟩ := (rowCut (r+1) (k+2)).mpr ⟨by omega, by omega⟩
        have hprev : 0 < side a b c (r,k) := by
          simp only [side, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hs ⊢
          linarith only [hs, h2]
        exact ((rowCut r k).mp ⟨by omega, hprev⟩).2
      · omega
    omega
  · rw [sum_filter, sum_entries_rows]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_Ioo, mem_Icc]
    exact rowCut r k


private def pref (r m : ℕ) : ℕ := ∑ i ∈ Icc 1 m, r.choose i

private lemma pref_zero (r : ℕ) : pref r 0 = 0 := by simp [pref]

private lemma pref_inc (r k : ℕ) : pref r (k+1) = pref r k + r.choose (k+1) :=
  by unfold pref; rw [Finset.sum_Icc_succ_top (by omega)]

private lemma pref_pascal (r k : ℕ) :
    pref (r+1) (k+1) = pref r k + pref r (k+1) + 1 := by
  induction k with
  | zero =>
    rw [pref_inc, pref_zero, pref_zero, pref_inc, pref_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right]
    omega
  | succ k ih =>
    rw [pref_inc (r+1) (k+1), ih, Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    have := pref_inc r k
    omega

private lemma pref_prev (r m : ℕ) (hm : 0 < m) :
    2 * pref r (m-1) ≤ pref (r+1) m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, pref_pascal, pref_inc]
  omega

private def mass (f : ℕ → ℕ) (r : ℕ) := ∑ j ∈ range (r+1), pref j (f j)
private lemma mass_succ (f : ℕ → ℕ) (r : ℕ) :
    mass f (r+1) = mass f r + pref (r+1) (f (r+1)) := sum_range_succ _ _

private lemma mass_le (f : ℕ → ℕ)
    (hs : ∀ r, f r = f (r+1)-1 ∨ f r = f (r+1)-2) (r : ℕ) :
    mass f r ≤ 2 * pref r (f r) := by
  induction r with
  | zero => simp [mass]; omega
  | succ r ih =>
    rw [mass_succ]
    have hm : f r ≤ f (r+1) - 1 := by specialize hs r; omega
    have h : pref r (f r) ≤ pref r (f (r+1)-1) :=
      sum_le_sum_of_subset (Icc_subset_Icc le_rfl hm)
    by_cases h0 : f (r+1) = 0
    · rw [h0] at h ⊢
      simp only [Nat.zero_sub, pref_zero] at h ⊢
      omega
    · have := pref_prev r (f (r+1)) (by omega)
      omega

-- The two predecessor widths use adjacent entries in the previous row.
private lemma backwards (r k : ℕ) (hk : k+2 ≤ r+1) :
    let c := (r+1).choose (k+2)
    let w := pref (r+1) (k+2)
    let u := c*(k+2)/(r+1)
    let v := (w+u-c-1)/2
    u = r.choose (k+1) ∧ v = pref r (k+1) ∧
    u*(k+1)/(r+2-(k+2)) = r.choose k ∧ v-u = pref r k := by
  dsimp only
  have hu : (r+1).choose (k+2) * (k+2) / (r+1) = r.choose (k+1) := by
    rw [← Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hu]
  have hv : (pref (r+1) (k+2) + r.choose (k+1) - (r+1).choose (k+2) - 1) / 2 =
      pref r (k+1) := by
    rw [pref_pascal r (k+1), Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    omega
  rw [hv]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Nat.choose_succ_right_eq, show r+2-(k+2) = r-k by omega,
      Nat.mul_div_cancel _ (by omega)]
  · rw [pref_inc, Nat.add_sub_cancel]

private lemma forward (r m : ℕ) :
    r.choose m * (r-m) / (m+1) = r.choose (m+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

private lemma cannot_reject (f : ℕ → ℕ) (hf : ∀ r, f r ≤ r)
    (hs : ∀ r, f r = f (r+1)-1 ∨ f r = f (r+1)-2) (r : ℕ) :
    reject r (f r) (r.choose (f r)) (pref r (f r)) (mass f r) = true → False := by
  induction r with
  | zero =>
    have h0 : f 0 = 0 := by have := hf 0; omega
    simp [reject, mass, h0, pref_zero]
  | succ r ih =>
    intro h
    have hprev := mass_le f hs r
    have hbound := mass_le f hs (r+1)
    have hsum := mass_succ f r
    have hstep := hs r
    rw [reject] at h
    by_cases hsmall : f (r+1) ≤ 1
    · have h0 : f r = 0 := by omega
      rw [h0, pref_zero] at hprev
      rw [if_pos hsmall, bne_iff_ne] at h
      exact h (by omega)
    rw [if_neg hsmall] at h
    have hlow : ¬ mass f (r+1) < pref (r+1) (f (r+1)) := by omega
    have hsub : mass f (r+1) - pref (r+1) (f (r+1)) = mass f r := by omega
    simp only [hlow, not_lt.mpr hbound, decide_false, Bool.false_or, Bool.and_eq_true, hsub] at h
    obtain ⟨k,hk⟩ : ∃ k, f (r+1) = k+2 := ⟨f (r+1)-2,by omega⟩
    rw [hk] at h hstep
    obtain ⟨u,v,u',v'⟩ := backwards r k (by have := hf (r+1); omega)
    have hm : k+2-1 = k+1 := by omega
    have hn : k+2-2 = k := by omega
    rw [hm, hn] at hstep
    rcases hstep with h1|h2
    · have e := h.1
      rw [hm, v, u] at e
      rw [h1] at ih
      exact ih e
    · have e := h.2
      rw [hm, hn, u', v'] at e
      rw [h2] at ih
      exact ih e

private lemma scan_sound (N t d m : ℕ) (h : scan N t d m (N.choose m) (pref N m) = true)
    (j : ℕ) (hlo : m ≤ j) (hhi : j < m+d) (hmid : N / 2 ≤ j) :
    reject N j (N.choose j) (pref N j) t = true := by
  induction d generalizing m with
  | zero => omega
  | succ d ih =>
    simp only [scan, Bool.and_eq_true] at h
    by_cases hm : m = j
    · subst m
      simpa [not_lt.mpr hmid] using h.1
    · have h' := h.2
      rw [forward, ← pref_inc] at h'
      exact ih (m+1) h' (by omega) (by omega)

/-- Any balanced cut in this cone gives a path that cannot be rejected by the scan. -/
private theorem no_balance (N : ℕ) (hN : 5 ≤ N) (hcheck : test N = true) (a b c : ℝ)
    (hb : b < 0) (h1 : 0 < a+b) (h2 : a+2*b ≤ 0)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (hp : 0 < side a b c (N,N/2)) (hn : side a b c (N,N-2) < 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) : False := by
  obtain ⟨f,hm,hu,hf,hs,hw⟩ := geometry N hN a b c hb h1 h2 hp hn
  have he := OMA.R_mse_4815847_R2_H2_R1.eq_half_of_balanced hv heq
  rw [hw] at he
  change mass f N + N + 1 = 2^N at he
  apply cannot_reject f hf hs N
  refine scan_sound N _ (N-2) 0 ?_ (f N) (Nat.zero_le _) (by omega) hm
  rw [pref_zero, Nat.choose_zero_right, show mass f N = 2^N-N-1 by omega]
  exact hcheck


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)


private def ok (i : ℕ) : Bool := decide (301 ≤ i) || test (i+5)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_0 : checkTree ok 3 0 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_8 : checkTree ok 3 8 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_16 : checkTree ok 3 16 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_24 : checkTree ok 3 24 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_32 : checkTree ok 3 32 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_40 : checkTree ok 3 40 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_48 : checkTree ok 3 48 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_56 : checkTree ok 3 56 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_64 : checkTree ok 3 64 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_72 : checkTree ok 3 72 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_80 : checkTree ok 3 80 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_88 : checkTree ok 3 88 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_96 : checkTree ok 3 96 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_104 : checkTree ok 3 104 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_112 : checkTree ok 3 112 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_120 : checkTree ok 3 120 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_128 : checkTree ok 3 128 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_136 : checkTree ok 3 136 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_144 : checkTree ok 3 144 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_152 : checkTree ok 3 152 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_160 : checkTree ok 3 160 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_168 : checkTree ok 3 168 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_176 : checkTree ok 3 176 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_184 : checkTree ok 3 184 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_192 : checkTree ok 3 192 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_200 : checkTree ok 3 200 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_208 : checkTree ok 3 208 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_216 : checkTree ok 3 216 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_224 : checkTree ok 3 224 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_232 : checkTree ok 3 232 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_240 : checkTree ok 3 240 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_248 : checkTree ok 3 248 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_256 : checkTree ok 3 256 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_264 : checkTree ok 3 264 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_272 : checkTree ok 3 272 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_280 : checkTree ok 3 280 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_288 : checkTree ok 3 288 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_296 : checkTree ok 3 296 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_304 : checkTree ok 3 304 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_312 : checkTree ok 3 312 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_320 : checkTree ok 3 320 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_328 : checkTree ok 3 328 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_336 : checkTree ok 3 336 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_344 : checkTree ok 3 344 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_352 : checkTree ok 3 352 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_360 : checkTree ok 3 360 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_368 : checkTree ok 3 368 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_376 : checkTree ok 3 376 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_384 : checkTree ok 3 384 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_392 : checkTree ok 3 392 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_400 : checkTree ok 3 400 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_408 : checkTree ok 3 408 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_416 : checkTree ok 3 416 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_424 : checkTree ok 3 424 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_432 : checkTree ok 3 432 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_440 : checkTree ok 3 440 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_448 : checkTree ok 3 448 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_456 : checkTree ok 3 456 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_464 : checkTree ok 3 464 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_472 : checkTree ok 3 472 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_480 : checkTree ok 3 480 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_488 : checkTree ok 3 488 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_496 : checkTree ok 3 496 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 7000000 in
private theorem cert_3_504 : checkTree ok 3 504 = true :=
  by decide +kernel
private theorem cert_4_0 : checkTree ok 4 0 = true :=
  checkTree_merge ok 3 0 cert_3_0 cert_3_8
private theorem cert_4_16 : checkTree ok 4 16 = true :=
  checkTree_merge ok 3 16 cert_3_16 cert_3_24
private theorem cert_4_32 : checkTree ok 4 32 = true :=
  checkTree_merge ok 3 32 cert_3_32 cert_3_40
private theorem cert_4_48 : checkTree ok 4 48 = true :=
  checkTree_merge ok 3 48 cert_3_48 cert_3_56
private theorem cert_4_64 : checkTree ok 4 64 = true :=
  checkTree_merge ok 3 64 cert_3_64 cert_3_72
private theorem cert_4_80 : checkTree ok 4 80 = true :=
  checkTree_merge ok 3 80 cert_3_80 cert_3_88
private theorem cert_4_96 : checkTree ok 4 96 = true :=
  checkTree_merge ok 3 96 cert_3_96 cert_3_104
private theorem cert_4_112 : checkTree ok 4 112 = true :=
  checkTree_merge ok 3 112 cert_3_112 cert_3_120
private theorem cert_4_128 : checkTree ok 4 128 = true :=
  checkTree_merge ok 3 128 cert_3_128 cert_3_136
private theorem cert_4_144 : checkTree ok 4 144 = true :=
  checkTree_merge ok 3 144 cert_3_144 cert_3_152
private theorem cert_4_160 : checkTree ok 4 160 = true :=
  checkTree_merge ok 3 160 cert_3_160 cert_3_168
private theorem cert_4_176 : checkTree ok 4 176 = true :=
  checkTree_merge ok 3 176 cert_3_176 cert_3_184
private theorem cert_4_192 : checkTree ok 4 192 = true :=
  checkTree_merge ok 3 192 cert_3_192 cert_3_200
private theorem cert_4_208 : checkTree ok 4 208 = true :=
  checkTree_merge ok 3 208 cert_3_208 cert_3_216
private theorem cert_4_224 : checkTree ok 4 224 = true :=
  checkTree_merge ok 3 224 cert_3_224 cert_3_232
private theorem cert_4_240 : checkTree ok 4 240 = true :=
  checkTree_merge ok 3 240 cert_3_240 cert_3_248
private theorem cert_4_256 : checkTree ok 4 256 = true :=
  checkTree_merge ok 3 256 cert_3_256 cert_3_264
private theorem cert_4_272 : checkTree ok 4 272 = true :=
  checkTree_merge ok 3 272 cert_3_272 cert_3_280
private theorem cert_4_288 : checkTree ok 4 288 = true :=
  checkTree_merge ok 3 288 cert_3_288 cert_3_296
private theorem cert_4_304 : checkTree ok 4 304 = true :=
  checkTree_merge ok 3 304 cert_3_304 cert_3_312
private theorem cert_4_320 : checkTree ok 4 320 = true :=
  checkTree_merge ok 3 320 cert_3_320 cert_3_328
private theorem cert_4_336 : checkTree ok 4 336 = true :=
  checkTree_merge ok 3 336 cert_3_336 cert_3_344
private theorem cert_4_352 : checkTree ok 4 352 = true :=
  checkTree_merge ok 3 352 cert_3_352 cert_3_360
private theorem cert_4_368 : checkTree ok 4 368 = true :=
  checkTree_merge ok 3 368 cert_3_368 cert_3_376
private theorem cert_4_384 : checkTree ok 4 384 = true :=
  checkTree_merge ok 3 384 cert_3_384 cert_3_392
private theorem cert_4_400 : checkTree ok 4 400 = true :=
  checkTree_merge ok 3 400 cert_3_400 cert_3_408
private theorem cert_4_416 : checkTree ok 4 416 = true :=
  checkTree_merge ok 3 416 cert_3_416 cert_3_424
private theorem cert_4_432 : checkTree ok 4 432 = true :=
  checkTree_merge ok 3 432 cert_3_432 cert_3_440
private theorem cert_4_448 : checkTree ok 4 448 = true :=
  checkTree_merge ok 3 448 cert_3_448 cert_3_456
private theorem cert_4_464 : checkTree ok 4 464 = true :=
  checkTree_merge ok 3 464 cert_3_464 cert_3_472
private theorem cert_4_480 : checkTree ok 4 480 = true :=
  checkTree_merge ok 3 480 cert_3_480 cert_3_488
private theorem cert_4_496 : checkTree ok 4 496 = true :=
  checkTree_merge ok 3 496 cert_3_496 cert_3_504
private theorem cert_5_0 : checkTree ok 5 0 = true :=
  checkTree_merge ok 4 0 cert_4_0 cert_4_16
private theorem cert_5_32 : checkTree ok 5 32 = true :=
  checkTree_merge ok 4 32 cert_4_32 cert_4_48
private theorem cert_5_64 : checkTree ok 5 64 = true :=
  checkTree_merge ok 4 64 cert_4_64 cert_4_80
private theorem cert_5_96 : checkTree ok 5 96 = true :=
  checkTree_merge ok 4 96 cert_4_96 cert_4_112
private theorem cert_5_128 : checkTree ok 5 128 = true :=
  checkTree_merge ok 4 128 cert_4_128 cert_4_144
private theorem cert_5_160 : checkTree ok 5 160 = true :=
  checkTree_merge ok 4 160 cert_4_160 cert_4_176
private theorem cert_5_192 : checkTree ok 5 192 = true :=
  checkTree_merge ok 4 192 cert_4_192 cert_4_208
private theorem cert_5_224 : checkTree ok 5 224 = true :=
  checkTree_merge ok 4 224 cert_4_224 cert_4_240
private theorem cert_5_256 : checkTree ok 5 256 = true :=
  checkTree_merge ok 4 256 cert_4_256 cert_4_272
private theorem cert_5_288 : checkTree ok 5 288 = true :=
  checkTree_merge ok 4 288 cert_4_288 cert_4_304
private theorem cert_5_320 : checkTree ok 5 320 = true :=
  checkTree_merge ok 4 320 cert_4_320 cert_4_336
private theorem cert_5_352 : checkTree ok 5 352 = true :=
  checkTree_merge ok 4 352 cert_4_352 cert_4_368
private theorem cert_5_384 : checkTree ok 5 384 = true :=
  checkTree_merge ok 4 384 cert_4_384 cert_4_400
private theorem cert_5_416 : checkTree ok 5 416 = true :=
  checkTree_merge ok 4 416 cert_4_416 cert_4_432
private theorem cert_5_448 : checkTree ok 5 448 = true :=
  checkTree_merge ok 4 448 cert_4_448 cert_4_464
private theorem cert_5_480 : checkTree ok 5 480 = true :=
  checkTree_merge ok 4 480 cert_4_480 cert_4_496
private theorem cert_6_0 : checkTree ok 6 0 = true :=
  checkTree_merge ok 5 0 cert_5_0 cert_5_32
private theorem cert_6_64 : checkTree ok 6 64 = true :=
  checkTree_merge ok 5 64 cert_5_64 cert_5_96
private theorem cert_6_128 : checkTree ok 6 128 = true :=
  checkTree_merge ok 5 128 cert_5_128 cert_5_160
private theorem cert_6_192 : checkTree ok 6 192 = true :=
  checkTree_merge ok 5 192 cert_5_192 cert_5_224
private theorem cert_6_256 : checkTree ok 6 256 = true :=
  checkTree_merge ok 5 256 cert_5_256 cert_5_288
private theorem cert_6_320 : checkTree ok 6 320 = true :=
  checkTree_merge ok 5 320 cert_5_320 cert_5_352
private theorem cert_6_384 : checkTree ok 6 384 = true :=
  checkTree_merge ok 5 384 cert_5_384 cert_5_416
private theorem cert_6_448 : checkTree ok 6 448 = true :=
  checkTree_merge ok 5 448 cert_5_448 cert_5_480
private theorem cert_7_0 : checkTree ok 7 0 = true :=
  checkTree_merge ok 6 0 cert_6_0 cert_6_64
private theorem cert_7_128 : checkTree ok 7 128 = true :=
  checkTree_merge ok 6 128 cert_6_128 cert_6_192
private theorem cert_7_256 : checkTree ok 7 256 = true :=
  checkTree_merge ok 6 256 cert_6_256 cert_6_320
private theorem cert_7_384 : checkTree ok 7 384 = true :=
  checkTree_merge ok 6 384 cert_6_384 cert_6_448
private theorem cert_8_0 : checkTree ok 8 0 = true :=
  checkTree_merge ok 7 0 cert_7_0 cert_7_128
private theorem cert_8_256 : checkTree ok 8 256 = true :=
  checkTree_merge ok 7 256 cert_7_256 cert_7_384
private theorem cert_9_0 : checkTree ok 9 0 = true :=
  checkTree_merge ok 8 0 cert_8_0 cert_8_256


private theorem complete (N : ℕ) (hl : 5 ≤ N) (hu : N ≤ 305) : test N = true := by
  have h := checkTree_sound ok 9 0 cert_9_0 (N-5) (by omega) (by omega)
  have he : ¬ 301 ≤ N-5 := by omega
  simpa only [ok, he, decide_false, Bool.false_or, Nat.sub_add_cancel hl] using h

end ModeratePascal

theorem OMA.solution : OMA.R_mse_4815847_R2_H2_R1_H1_R1.H1 := by
  intro N hl hu a b c _ hb h1 h2 hv _ hp hn heq
  exact ModeratePascal.no_balance N hl (ModeratePascal.complete N hl hu) a b c hb h1 h2 hv hp hn heq
