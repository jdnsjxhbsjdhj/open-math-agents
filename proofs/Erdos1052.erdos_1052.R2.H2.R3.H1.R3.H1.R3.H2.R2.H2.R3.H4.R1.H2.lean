import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3_H4_R1
import Mathlib

/-!
For a simple seed r, discard roots whose descendants use up a prime of the
fixed odd core. The least descendant of each remaining root is a distinct
Mersenne prime. Its exponent m locates the relative deficit of r from the
next power of two in the interval [2^(-m), 4·2^(-m)). These intervals are
disjoint for odd prime exponents. The residual question counts the occupied
intervals without a reachability relation.
-/
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier terminal injection and Mersenne exponent analysis: Kimi K3.1 Pro (OpenCode).
-- Uses: @Rexarrior, notes #539426, #541104 and #542132.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/103311
-- Forest and reciprocal lemmas by @Rexarrior and @AlfredMelson (PR #52600).
open scoped BigOperators
namespace E1052FixedCore.NearMersenne

/-- Total reciprocal weight is bounded by the budgets of terminal vertices. -/
theorem flow_sum (T : Finset ℕ) (g : ℕ → ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ T, 1 / (q : ℚ) ≤ w q)
    (hstep : ∀ q ∈ T, g q ∈ T → w q ≤ w (g q) - 1 / (g q : ℚ))
    (hinj : ∀ q ∈ T, ∀ r ∈ T, g q ∈ T → g q = g r → q = r) :
    ∑ q ∈ T, 1 / (q : ℚ) ≤ ∑ q ∈ T.filter (fun q => g q ∉ T), w q := by
  classical
  let U := T.filter (fun q => g q ∈ T)
  have hsub : U.image g ⊆ T := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hq).2
  have hU : ∑ q ∈ U, w q ≤ ∑ q ∈ T, (w q - 1/(q:ℚ)) := by
    calc ∑ q ∈ U, w q ≤ ∑ q ∈ U, (w (g q) - 1/(g q : ℚ)) :=
            Finset.sum_le_sum fun q hq => hstep q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
         _ = ∑ q ∈ U.image g, (w q - 1/(q:ℚ)) := by
            symm
            apply Finset.sum_image
            intro q hq r hr he
            exact hinj q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1
              (Finset.mem_filter.mp hq).2 he
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => sub_nonneg.mpr (hw q hq))
  rw [Finset.sum_sub_distrib] at hU
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun q => g q ∈ T) w
  change (∑ q ∈ U, w q) + _ = _ at hsplit
  linarith

/-- A finite product is at most the geometric majorant for its reciprocal sum. -/
theorem product_majorant (T : Finset ℕ) (h : (∑ q ∈ T, 1/(q:ℚ)) < 1) :
    (∏ q ∈ T, (1+1/(q:ℚ))) * (1-∑ q ∈ T, 1/(q:ℚ)) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    rw [Finset.sum_insert hv] at h
    rw [Finset.prod_insert hv,Finset.sum_insert hv]
    have h0 : (0:ℚ) ≤ 1/v := by positivity
    have hs : (0:ℚ) ≤ ∑ q ∈ T, 1/(q:ℚ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp : (0:ℚ) ≤ ∏ q ∈ T, (1+1/(q:ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
    have h' := ih (by linarith)
    calc
       _ = (∏ q ∈ T, (1+1/(q:ℚ))) *
          ((1+1/(v:ℚ))*(1-(1/v + ∑ q ∈ T, 1/(q:ℚ)))) := by ring
       _ ≤ (∏ q ∈ T, (1+1/(q:ℚ)))*(1-∑ q ∈ T, 1/(q:ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hp
          nlinarith [mul_nonneg h0 hs, sq_nonneg (1/(v:ℚ))]
       _ ≤ 1 := h'
end E1052FixedCore.NearMersenne
namespace E1052FixedCore.NearMersenne

def coeff (B D : Finset ℕ) (q : ℕ) : ℚ :=
  if q∈B then 3/2 else if q∈D then 7/4 else 2

theorem coeff_bounds (B D : Finset ℕ) (q : ℕ) : 1 ≤ coeff B D q ∧ coeff B D q ≤ 2 := by
  by_cases hb : q∈B <;> by_cases hd : q∈D <;> norm_num [coeff,hb,hd]

theorem coeff_B {B D : Finset ℕ} {q : ℕ} (hq : q ∈ B) : coeff B D q = 3/2 := by
  simp [coeff,hq]

theorem coeff_D {B D : Finset ℕ} {q : ℕ} (hq : q ∈ D) : coeff B D q ≤ 7/4 := by
  simp only [coeff,if_pos hq]
  split <;> norm_num

theorem edge_ratio {q c : ℕ} (hq : q.Prime) (hq2 : q≠2) (hc : c.Prime) (hc2 : c≠2)
    (hd : c ∣ q+1) : ∃ m : ℕ, 2 ≤ m ∧ (m=2 ∨ 4 ≤ m) ∧ q+1=m*c := by
  obtain ⟨m,hm⟩ := hd
  have h1 : (q+1)%2=0 := by have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); omega
  rw [hm,Nat.mul_mod,Nat.odd_iff.mp (hc.odd_of_ne_two hc2)] at h1
  simp only [Nat.one_mul,Nat.mod_mod] at h1
  have hp : m≠0 := by rintro rfl; simp at hm
  exact ⟨m,by omega,by omega,by simpa [Nat.mul_comm] using hm⟩

theorem weight_step (B D : Finset ℕ) {q c : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (hc : c.Prime) (hc2 : c≠2) (hd : c ∣ q+1)
    (hB : c∈B → q+1≠2*c) (hD : c∈D → q+1=2*c → q∈B) :
    coeff B D q / ((q:ℚ)-1) ≤ coeff B D c / ((c:ℚ)-1) - 1/(c:ℚ) := by
  obtain ⟨m,hm,hm',he⟩ := edge_ratio hq hq2 hc hc2 hd
  have hn : 1+coeff B D q/(m:ℚ) ≤ coeff B D c := by
    have hm1 : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [← le_sub_iff_add_le', div_le_iff₀ hm1]
    have hbound := (coeff_bounds B D q).2
    by_cases hb : c∈B
    · rw [coeff_B hb]
      have h4 : 4 ≤ m := by
        rcases hm' with h | h
        · exact False.elim (hB hb (h ▸ he))
        · exact h
      have h4' : (4:ℚ) ≤ m := by exact_mod_cast h4
      linarith
    · by_cases hcd : c∈D
      · simp only [coeff,if_neg hb,if_pos hcd]
        rcases hm' with hm2|hm4
        · have hqb := hD hcd (hm2 ▸ he)
          norm_num [hqb,hm2]
        · have hm4' : (4:ℚ) ≤ m := by exact_mod_cast hm4
          change coeff B D q ≤ (7/4-1)*(m:ℚ)
          linarith
      · simp only [coeff,if_neg hb,if_neg hcd]
        change coeff B D q ≤ (2-1)*(m:ℚ)
        have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
        linarith
  have c2 : (2:ℚ) ≤ c := by exact_mod_cast hc.two_le
  have q2 : (2:ℚ) ≤ q := by exact_mod_cast hq.two_le
  have m2 : (2:ℚ) ≤ m := by exact_mod_cast hm
  have he' : (q:ℚ)+1 = (m:ℚ)*c := by exact_mod_cast he
  have hden : (m:ℚ)*((c:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith
  have hnon := (coeff_bounds B D q).1
  have h1 : 1/(c:ℚ) ≤ 1/((c:ℚ)-1) := by
    apply one_div_le_one_div_of_le (by linarith); linarith
  have h2 : coeff B D q/((q:ℚ)-1) ≤ (coeff B D q/(m:ℚ))/((c:ℚ)-1) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith)) hden
  have h3 := div_le_div_of_nonneg_right hn (show 0 ≤ (c:ℚ)-1 by linarith)
  rw [add_div] at h3
  linarith

theorem profile_leaves (T B D : Finset ℕ)
    (hT : ∀ q∈T, q.Prime ∧ q≠2)
    (hcl : ∀ q∈T, ∀ c, c.Prime → c≠2 → c∣q+1 → c∈T)
    (huni : ∀ c∈T, ∀ q∈T, ∀ r∈T, c∣q+1 → c∣r+1 → q=r)
    (hB : ∀ q∈T, ∀ c∈B, q+1≠2*c) (hD : ∀ q∈T, ∀ c∈D, q+1=2*c → q∈B) :
    ∃ L⊆T, (∀ q∈L, ∃ k : ℕ, q+1=2^k) ∧
      (∑ q∈T, 1/(q:ℚ)) ≤ ∑ q∈L, coeff B D q/((q:ℚ)-1) := by
  classical
  let child (q : ℕ) := ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣q+1
  let g (q : ℕ) := if h : child q then h.choose else 1
  have gspec (q : ℕ) (h : child q) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 := by
    simpa [g,h] using h.choose_spec
  have gdvd (q : ℕ) : g q ∣ q+1 := by
    by_cases h : child q
    · exact (gspec q h).2.2
    · simp [g,h]
  let L := T.filter (fun q => g q ∉ T)
  refine ⟨L,Finset.filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨hqT,hn⟩ := Finset.mem_filter.mp hq
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with H|⟨c,hc,hd,ho⟩
    · exact H
    · have h2 : c≠2 := by rintro rfl; exact absurd ho (by decide)
      have H := gspec q ⟨c,hc,h2,hd⟩
      exact False.elim (hn (hcl q hqT _ H.1 H.2.1 H.2.2))
  · apply flow_sum T g
    · intro q hq
      have h2 : (2:ℚ) ≤ q := by exact_mod_cast (hT q hq).1.two_le
      have h := (coeff_bounds B D q).1
      calc 1/(q:ℚ) ≤ 1/((q:ℚ)-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
           _ ≤ _ := div_le_div_of_nonneg_right h (by linarith)
    · intro q hq hc
      exact weight_step B D (hT _ hq).1 (hT _ hq).2 (hT _ hc).1 (hT _ hc).2
        (gdvd q) (hB q hq _) (hD q hq _)
    · intro q hq r hr hc he
      exact huni _ hc _ hq _ hr (gdvd q) (he ▸ (gdvd r))

end E1052FixedCore.NearMersenne
namespace E1052FixedCore.NearMersenne

open scoped BigOperators

/-- A single Mersenne reciprocal is bounded by its normalized exponent weight. -/
theorem single_reciprocal {q t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hq : q+1 = 2^(t+h)) :
    1/((q:ℚ)-1) ≤ 1/((2:ℚ)^h*((2:ℚ)^t-1)) := by
  have ht' : 0 < (2:ℚ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have htwo : (2:ℚ) ≤ (2:ℚ)^h := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) hh
  have hcast : (q:ℚ)+1 = (2:ℚ)^(t+h) := by exact_mod_cast hq
  rw [pow_add] at hcast
  apply one_div_le_one_div_of_le (mul_pos (by positivity) ht')
  nlinarith only [hcast, htwo]

private theorem geom_quarter (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/4:ℚ)^j) = (4/3:ℚ)*(1-(1/4:ℚ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The combined weight of distinct Mersenne exponents with spacing two. -/
theorem spaced_reciprocal (t h : ℕ) (L : Finset ℕ) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hL : ∀ q ∈ L, ∃ j : ℕ, q+1 = 2^(t+h+2*j)) :
    (∑ q ∈ L, 1/((q:ℚ)-1)) ≤ (4/3)/((2:ℚ)^h*((2:ℚ)^t-1)) := by
  classical
  let D := (2:ℚ)^h*((2:ℚ)^t-1)
  have ht' : 0 < (2:ℚ)^t-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hD : 0 < D := mul_pos (by positivity) ht'
  let idx (q : ℕ) := if hq : q ∈ L then (hL q hq).choose else 0
  have hidx (q : ℕ) (hq : q ∈ L) : q+1 = 2^(t+h+2*idx q) := by
    simpa only [idx, dif_pos hq] using (hL q hq).choose_spec
  have hinj : Set.InjOn idx (L : Set ℕ) := by
    intro q hq q' hq' he
    have hq₁ := hidx q hq
    have hq₂ := hidx q' hq'
    rw [he] at hq₁
    omega
  let J := L.image idx
  let N := J.sup id + 1
  have hJ : J ⊆ Finset.range N := by
    intro j hj
    have hj' : j ≤ J.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.mpr (by omega)
  have hs : (∑ j ∈ J, (1/4:ℚ)^j) ≤ 4/3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (1/4:ℚ)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)
      _ = (4/3:ℚ)*(1-(1/4:ℚ)^N) := geom_quarter N
      _ ≤ 4/3 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (sub_le_self (1:ℚ) (show (0:ℚ) ≤ (1/4:ℚ)^N by positivity)) (by norm_num : (0:ℚ) ≤ 4/3)
  have hs₁ : (∑ q ∈ L, (1/4:ℚ)^(idx q)) = ∑ j ∈ J, (1/4:ℚ)^j :=
    (Finset.sum_image hinj).symm
  calc
    (∑ q ∈ L, 1/((q:ℚ)-1)) ≤ ∑ q ∈ L, (1/4:ℚ)^(idx q)/D := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        _ ≤ 1/((2:ℚ)^(h+2*idx q)*((2:ℚ)^t-1)) :=
          single_reciprocal ht (by omega) (by simpa only [Nat.add_assoc] using hidx q hq)
        _ = _ := by
          dsimp only [D]
          simp only [pow_add, pow_mul, div_pow, one_pow]
          norm_num
          field_simp [ht'.ne']
    _ = (∑ q ∈ L, (1/4:ℚ)^(idx q))/D := (Finset.sum_div _ _ _).symm
    _ ≤ (4/3)/D := div_le_div_of_nonneg_right (hs₁.trans_le hs) hD.le

end E1052FixedCore.NearMersenne

open E1052FixedCore.NearMersenne
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3_H4_R1.H2 := by
  intro T q r m W hq least hm primes closed unique lo hi hab
  have pm : m.Prime := by
    apply Nat.Prime.of_mersenne (p := m)
    have h : mersenne m = q := by unfold mersenne; omega
    rw [h]
    exact (primes q hq).1
  have rq : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have qq : (0:ℚ) < q := by exact_mod_cast (primes q hq).1.pos
  have qeq : (q:ℚ) + 1 = 2^m := by exact_mod_cast hm
  have lower : (2:ℚ)^W ≤ (2^W-r)*2^m := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun t : ℕ => 1+1/(t:ℚ))
      (Finset.singleton_subset_iff.mpr hq) (by intro t _; positivity)
      (fun t _ _ => le_add_of_nonneg_right (by positivity))
    rw [Finset.prod_singleton,hab,le_div_iff₀ rq] at h
    have h' := mul_le_mul_of_nonneg_right h qq.le
    rw [← qeq]
    field_simp at h'
    nlinarith
  refine ⟨pm, ?_, ?_⟩
  · have aux : ((2^W:ℕ):ℚ) ≤ ((2^W-r:ℕ):ℚ) * ((2^m:ℕ):ℚ) := by
      rw [Nat.cast_sub lo.le]
      push_cast
      exact lower
    exact_mod_cast aux
  · by_cases small : m = 2
    · rw [small]
      norm_num
      omega
    have odd := pm.odd_of_ne_two small
    have big : 3 ≤ m := by have := pm.two_le; omega
    obtain ⟨L,sub,leaf,flow⟩ := profile_leaves T ∅ ∅ primes closed unique
      (by simp) (by simp)
    have spacing : ∀ t ∈ L, ∃ j : ℕ, t+1 = 2^(m-1+1+2*j) := by
      intro t ht
      obtain ⟨k,hk⟩ := leaf t ht
      have pk : k.Prime := by
        apply Nat.Prime.of_mersenne (p := k)
        have h : mersenne k = t := by unfold mersenne; omega
        rw [h]
        exact (primes t (sub ht)).1
      have mk : m ≤ k := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [← hm,← hk]
        exact Nat.add_le_add_right (least t (sub ht)) _
      have ko := pk.odd_of_ne_two (by omega)
      obtain ⟨u,hu⟩ := odd
      obtain ⟨v,hv⟩ := ko
      refine ⟨v-u,?_⟩
      rw [show m-1+1+2*(v-u)=k by omega]
      exact hk
    have hsum := spaced_reciprocal (m-1) 1 L (by omega) (by decide) spacing
    have mass : (∑ t ∈ T, 1/(t:ℚ)) < 4/2^m := by
      have ie : (2:ℚ)^1 * (2^(m-1)-1) = 2^m-2 := by
        rw [mul_sub,←pow_add,show 1+(m-1)=m by omega]
        ring
      rw [ie] at hsum
      have pow8 : (8:ℚ) ≤ 2^m := by
        calc
          _ = (2:ℚ)^3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) big
      calc
        _ ≤ ∑ t ∈ L, coeff ∅ ∅ t / ((t:ℚ)-1) := flow
        _ = 2 * ∑ t ∈ L, 1 / ((t:ℚ)-1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          simp [coeff,div_eq_mul_inv]
        _ ≤ 2 * ((4/3)/(2^m-2)) := by gcongr
        _ < 4/2^m := by
          rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by positivity)]
          linarith
    have pow8 : (8:ℚ) ≤ 2^m := by
      calc
        _ = (2:ℚ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) big
    have below : (4:ℚ)/2^m < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have prod := product_majorant T (mass.trans below)
    rw [hab,div_mul_eq_mul_div,div_le_iff₀ rq,one_mul] at prod
    have upper : ((2:ℚ)^W-r)*2^m < 4*2^W := by
      have h := mul_lt_mul_of_pos_left mass (show (0:ℚ) < 2^W by positivity)
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at h
      have h' := mul_le_mul_of_nonneg_right prod (show (0:ℚ) ≤ 2^m by positivity)
      linarith
    have aux : ((2^W-r:ℕ):ℚ) * ((2^m:ℕ):ℚ) < 4*((2^W:ℕ):ℚ) := by
      rw [Nat.cast_sub lo.le]
      push_cast
      exact upper
    exact_mod_cast aux
