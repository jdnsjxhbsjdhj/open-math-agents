import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1

-- Reduction Erdos897.erdos_897.variants.parts.ii.R1.H1.R2 of step Erdos897.erdos_897.variants.parts.ii.R1.H1
-- Credit: @erubboli

/-!
A mean-value obstruction to bounded ratios. In the nonzero residues mod p,
pair each d with e = -1/d. Then p divides de+1: summing over d gives
(p-1) f(p) ≤ 2 C f((p-1)!) for every sufficiently large prime. In particular,
sparse prime spikes cannot work if the factorial means stay logarithmic.

More quantitatively, splitting n! at its midpoint costs only the value at
a binomial coefficient bounded by 2^n. The mean inequality and this split
bootstrap each other to give a *polylogarithmic* bound on prime values.
This is much stronger than the polynomial bound from dyadic descent on
individual values. It still leaves both regular and oscillating growth
of the normalized factorial means open.
-/

namespace OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R2

open Finset Real Filter

/-- The large-mean regime, restricted to polylogarithmic prime values. -/
def H1 : Prop := ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b) →
    (∀ p : ℕ, p.Prime → 0 < f p) →
    (∃ (A : ℝ) (d : ℕ), ∀ p : ℕ, p.Prime → f p ≤ A * (Real.log p)^d) →
    (∀ B : ℝ, ∀ᶠ n : ℕ in atTop, B * n * Real.log n < f n.factorial) →
    ∀ (C : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ C < f (n+1) / f n

/-- The oscillating-mean regime: unbounded normalized factorial means,
but bounded along a subsequence. -/
def H2 : Prop := ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b) →
    (∀ p : ℕ, p.Prime → 0 < f p) →
    (∃ (A : ℝ) (d : ℕ), ∀ p : ℕ, p.Prime → f p ≤ A * (Real.log p)^d) →
    (∀ B : ℝ, ∃ n : ℕ, 2 ≤ n ∧ B * n * Real.log n < f n.factorial) →
    (∃ B : ℝ, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ f n.factorial ≤ B * n * Real.log n) →
    ∀ (C : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ C < f (n+1) / f n

variable {f : ℕ → ℝ}

lemma neg_inverse (p : ℕ) (hp : p.Prime) :
    ∃ e : ℕ → ℕ, (∀ a ∈ Ico 1 p, e a ∈ Ico 1 p) ∧
      (∀ a ∈ Ico 1 p, e (e a) = a) ∧ ∀ a ∈ Ico 1 p, p ∣ a * e a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let e (a : ℕ) := (-(a : ZMod p)⁻¹).val
  have nz (a : ℕ) (ha : a ∈ Ico 1 p) : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  have ec (a : ℕ) : (e a : ZMod p) = -(a : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  refine ⟨e,?_,?_,?_⟩
  · intro a ha
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩
    intro hz
    have h := ec a
    rw [hz,Nat.cast_zero] at h
    exact neg_ne_zero.mpr (inv_ne_zero (nz a ha)) h.symm
  · intro a ha
    change (-(e a : ZMod p)⁻¹).val = a
    rw [ec,inv_neg,inv_inv,neg_neg,ZMod.val_natCast_of_lt (mem_Ico.mp ha).2]
  · intro a ha
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_mul,Nat.cast_one,ec,
      mul_neg,mul_inv_cancel₀ (nz a ha),neg_add_cancel]

variable (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
  (hp : ∀ p : ℕ, p.Prime → 0 < f p)

include ha in
lemma at_one : f 1 = 0 := by
  have := ha 1 1 one_pos one_pos
  simp only [one_mul] at this
  linarith

include ha hp in
lemma value_pos (n : ℕ) (hn : 1 < n) : 0 < f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain ⟨m,he⟩ := Nat.minFac_dvd n
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he; omega)
    have hmn : m < n := (lt_mul_of_one_lt_left hm hq.one_lt).trans_eq he.symm
    conv_rhs => rw [he,ha _ _ hq.pos hm]
    rcases eq_or_lt_of_le (show 1 ≤ m from hm) with heq | hgt
    · rw [← heq,at_one ha,add_zero]; exact hp _ hq
    · exact add_pos (hp _ hq) (ih _ hmn hgt)

include ha in
lemma factorial_sum (n : ℕ) : f n.factorial = ∑ i ∈ Ico 1 (n+1), f i := by
  induction n with
  | zero => simp [at_one ha]
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega), Nat.factorial_succ,
      ha _ _ (Nat.succ_pos _) (Nat.factorial_pos _), ih, add_comm]

include ha hp in
lemma prime_mean {C : ℝ} {N : ℕ} (hC : ∀ n, N ≤ n → f (n+1) / f n ≤ C)
    (p : ℕ) (hpr : p.Prime) (hl : N+3 ≤ p) :
    ((p-1:ℕ) : ℝ) * f p ≤ 2*C * f (p-1).factorial := by
  obtain ⟨e,hem,hei,hed⟩ := neg_inverse p hpr
  have pair (a : ℕ) (hx : a ∈ Ico 1 p) : f p ≤ C * (f a + f (e a)) := by
    obtain ⟨m,hm⟩ := hed a hx
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; omega)
    have hlower : p ≤ a*e a + 1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨m,hm⟩
    have h0 := value_pos ha hp (a*e a) (by omega)
    have hm' : 0 ≤ f m := by
      rcases eq_or_lt_of_le (show 1 ≤ m from hm0) with he | hg
      · rw [← he,at_one ha]
      · exact (value_pos ha hp _ hg).le
    have h := (div_le_iff₀ h0).mp (hC _ (by omega))
    rw [hm,ha _ _ hpr.pos hm0,ha _ _ (mem_Ico.mp hx).1 (mem_Ico.mp (hem a hx)).1] at h
    exact (le_add_of_nonneg_right hm').trans h
  have perm : ∑ a ∈ Ico 1 p, f (e a) = ∑ a ∈ Ico 1 p, f a :=
    sum_nbij' e e hem hem hei hei (fun _ _ => rfl)
  have tot := sum_le_sum pair
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum, sum_add_distrib, perm] at tot
  rw [factorial_sum ha, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  exact tot.trans_eq (by ring)

include ha in
lemma slope_bound {L : ℝ} (n : ℕ) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → f p ≤ L * log p) : f n ≤ L * log n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp [at_one ha]
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ia ib =>
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [ha _ _ ha0 hb0,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add]
    exact add_le_add (ia ha0 fun p hq hd => h p hq (dvd_mul_of_dvd_left hd _))
      (ib hb0 fun p hq hd => h p hq (dvd_mul_of_dvd_right hd _))

/-- A logarithmic step of length δ pays for an L times lower-degree error. -/
lemma power_step {x y δ L : ℝ} {d : ℕ} (hx : 0 < x) (hy : 0 ≤ y) (hδ : 0 < δ)
    (hd : 2*L ≤ d*δ) (hL : 0 ≤ L) (hxl : 2*L ≤ x) (hxy : y+δ ≤ x) :
    y^(d+1) + L*x^d ≤ x^(d+1) := by
  have hyx : y ≤ x := by linarith
  have ht : y^d + d * δ / x * y^d ≤ x^d := by
    have h1 : (1+δ/x)*y ≤ x := by
      rw [add_mul,one_mul]
      rw [div_mul_eq_mul_div]
      exact le_trans (add_le_add_right ((div_le_iff₀ hx).mpr
        (mul_le_mul_of_nonneg_left hyx hδ.le)) y) hxy
    calc
      _ = (1+(d:ℝ)*(δ/x))*y^d := by ring
      _ ≤ (1+δ/x)^d*y^d := mul_le_mul_of_nonneg_right
        (one_add_mul_le_pow (by linarith [show 0 ≤ δ/x by positivity]) d) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 _
  have ht' : y^d*x + d*δ*y^d ≤ x^d*x := by
    have h := mul_le_mul_of_nonneg_right ht hx.le
    rwa [add_mul,mul_right_comm (_ / x),div_mul_cancel₀ _ hx.ne'] at h
  rw [pow_succ,pow_succ]
  by_cases hb : 2*y^d ≤ x^d
  · nlinarith only [mul_le_mul_of_nonneg_left hyx (show 0 ≤ y^d by positivity),
      mul_le_mul_of_nonneg_right hb hx.le,mul_le_mul_of_nonneg_right hxl (show 0 ≤ x^d by positivity)]
  · nlinarith only [ht',mul_le_mul_of_nonneg_left hyx (show 0 ≤ y^d by positivity),
      mul_le_mul_of_nonneg_left (le_of_not_ge hb) hL,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ y^d by positivity)]

include ha hp in
lemma polylog {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (hC : ∀ n, N ≤ n → f (n+1) / f n ≤ C) :
    ∃ (A : ℝ) (d : ℕ), ∀ p : ℕ, p.Prime → f p ≤ A * (log p)^d := by
  let δ := log (3/2 : ℝ)
  have hδ : 0 < δ := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  have hc0 : 0 < C := by linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (4*C / δ)
  have hd' : 2*(2*C) ≤ d*δ := by linarith [(div_lt_iff₀ hδ).mp hd]
  obtain ⟨M,hM⟩ := (eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4*C))))
  let T := max M (N+3)
  let g (n : ℕ) := max (f n) (f n.factorial) / (log n)^(d+1)
  obtain ⟨B,hB⟩ := ((range T).image g).bddAbove
  let A := max 1 B
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound (n : ℕ) (hn : 0 < n) :
      (n.Prime → f n ≤ 2*C*A * (log n)^(d+1)) ∧
        f n.factorial ≤ A * n * (log n)^(d+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with rfl | hn1
    · simp [at_one ha]
    have hn' : (1:ℝ) < n := by exact_mod_cast hn1
    have hnlog := Real.log_pos hn'
    by_cases ht : n < T
    · have hb : g n ≤ B := hB (mem_image_of_mem g (mem_range.mpr ht))
      have hm := (div_le_iff₀ (by positivity : 0 < (log n)^(d+1))).mp (hb.trans (le_max_right 1 B))
      constructor
      · intro _
        exact (le_max_left _ _).trans (hm.trans (mul_le_mul_of_nonneg_right
          (by nlinarith : max 1 B ≤ 2*C*A) (by positivity)))
      · exact (le_max_right _ _).trans (hm.trans (mul_le_mul_of_nonneg_right
          (by change A ≤ A * n; nlinarith) (by positivity)))
    have hnM : M ≤ n := (le_max_left _ _).trans (le_of_not_gt ht)
    have hnN : N+3 ≤ n := (le_max_right _ _).trans (le_of_not_gt ht)
    have hx : 2*(2*C) ≤ log n := by have h : 4*C ≤ log n := hM n hnM; linarith
    have hprime (hnp : n.Prime) : f n ≤ 2*C*A * (log n)^(d+1) := by
      have hpos : 0 < n-1 := by omega
      have hlo : log (n-1:ℕ) ≤ log n := Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le _ _)
      have hlog : 0 ≤ log (n-1:ℕ) := Real.log_nonneg (by exact_mod_cast hpos)
      apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n-1:ℕ) : ℝ))
      refine (prime_mean ha hp hC _ hnp hnN).trans ?_
      calc
        _ ≤ 2*C * (A * (↑(n-1:ℕ)) * (log (n-1:ℕ))^(d+1)) :=
          mul_le_mul_of_nonneg_left (ih _ (by omega) hpos).2 (by positivity)
        _ ≤ 2*C * (A * (↑(n-1:ℕ)) * (log n)^(d+1)) := by gcongr
        _ = _ := by ring
    refine ⟨hprime,?_⟩
    let k := n/2
    have hk : 0 < k := by unfold k; omega
    have hkn : k < n := by unfold k; omega
    have hs (m : ℕ) (hm : 0 < m) (hm' : m < n) (hhalf : 3*m ≤ 2*n) :
        f m.factorial + A * m * (2*C * (log n)^d) ≤ A * m * (log n)^(d+1) := by
      have hgap : log m + δ ≤ log n := by
        unfold δ
        rw [← Real.log_mul (by positivity) (by norm_num)]
        apply Real.log_le_log (by positivity)
        have h : (3 : ℝ)*m ≤ 2*n := by exact_mod_cast hhalf
        linarith
      have step := power_step hnlog (Real.log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m))
        hδ hd' (by positivity) hx hgap
      have ht' := mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ A * m)
      rw [mul_add] at ht'
      exact (add_le_add_left (ih m hm' hm).2 _).trans ht'
    have hsplit := Nat.choose_mul_factorial_mul_factorial hkn.le
    have hbin : f (n.choose k) ≤ A * n * (2*C * (log n)^d) := by
      have hz := Nat.choose_pos hkn.le
      have hl : log (n.choose k) ≤ n := by
        have hu : log (n.choose k) ≤ log ((2:ℝ)^n) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.choose_le_two_pow n k)
        rw [Real.log_pow] at hu
        exact hu.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
      refine (slope_bound ha _ hz (L := 2*C*A * (log n)^d) ?_).trans
        ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring))
      intro p hpr hpd
      have hpn : p ≤ n := hpr.dvd_factorial.mp (by rw [← hsplit]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpd _) _)
      have hpa : f p ≤ 2*C*A * (log p)^(d+1) := by
        rcases hpn.eq_or_lt with rfl | hlt
        · exact hprime hpr
        · exact (ih _ hlt hpr.pos).1 hpr
      have hp0 := hpr.one_lt
      have hpl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp0.le)
      refine hpa.trans ?_
      rw [pow_succ,← mul_assoc]
      gcongr
    have hu := hs k hk hkn (by unfold k; omega)
    have hv := hs (n-k) (by omega) (by omega) (by unfold k; omega)
    rw [← hsplit, ha _ _ (Nat.mul_pos (Nat.choose_pos hkn.le) (Nat.factorial_pos _))
      (Nat.factorial_pos _), ha _ _ (Nat.choose_pos hkn.le) (Nat.factorial_pos _)]
    rw [Nat.cast_sub hkn.le] at hv
    linarith only [hu,hv,hbin]
  exact ⟨2*C*A,d+1,fun p hpr => (bound p hpr.pos).1 hpr⟩

include ha hp in
lemma factorial_escape {C : ℝ} {N : ℕ} (hc : 1 ≤ C)
    (hC : ∀ n, N ≤ n → f (n+1) / f n ≤ C)
    (hu : ∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p)
    (B : ℝ) : ∃ n : ℕ, 2 ≤ n ∧ B * n * Real.log n < f n.factorial := by
  let g (p : ℕ) := f p / log p
  obtain ⟨D,hD⟩ := ((range (N+3)).image g).bddAbove
  obtain ⟨p,hpr,hh⟩ := hu (max D (2*C*max B 0))
  have hl : 0 < log p := Real.log_pos (by exact_mod_cast hpr.one_lt)
  have hbig : N+3 ≤ p := by
    by_contra! h
    have hg : g p ≤ D := hD (mem_image_of_mem g (mem_range.mpr h))
    exact (not_lt_of_ge (hg.trans (le_max_left _ _))) ((lt_div_iff₀ hl).mpr hh)
  have hpp : 2 ≤ p-1 := by omega
  have hlog : 0 ≤ log (p-1 : ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p-1 by omega))
  have hle : log (p-1 : ℕ) ≤ log p :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le _ _)
  have hc0 : 0 < C := by linarith
  refine ⟨p-1,hpp,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*C)
  calc
    _ ≤ 2*C * (max B 0 * ↑(p-1:ℕ) * log p) := by gcongr; exact le_max_left _ _
    _ = ↑(p-1:ℕ) * (2*C*max B 0 * log p) := by ring
    _ < ↑(p-1:ℕ) * f p := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le) hh) (by positivity)
    _ ≤ _ := prime_mean ha hp hC _ hpr hbig

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_ii_R1.H1 := by
  intro h₁ h₂ f hadd hpos hu C N
  by_contra! h
  have hc := le_max_right C 1
  have hC (n : ℕ) (hn : N ≤ n) := (h n hn).trans (le_max_left C 1)
  have hpoly := polylog hadd hpos hc hC
  have hes := factorial_escape hadd hpos hc hC hu
  by_cases hreg : ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, B * n * Real.log n < f n.factorial
  · obtain ⟨n,hn,he⟩ := h₁ f hadd hpos hpoly hreg C N
    exact (h n hn).not_gt he
  · simp only [eventually_atTop] at hreg
    push Not at hreg
    obtain ⟨n,hn,he⟩ := h₂ f hadd hpos hpoly hes hreg C N
    exact (h n hn).not_gt he

end OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R2
