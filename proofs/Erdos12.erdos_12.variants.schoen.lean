import FormalConjectures.ErdosProblems.«12»

section
open Finset Real MeasureTheory Set intervalIntegral
open scoped ComplexConjugate

private noncomputable def ph (b : ℕ) (x : ℝ) : ℂ := fourier (b : ℤ) (x : AddCircle (1 : ℝ))
private noncomputable def wv (B : Finset ℕ) (x : ℝ) : ℂ := ∑ b ∈ B, ph b x

private lemma me (B : Finset ℕ) (q : ℕ) (hq : 0 < q) (hn : ∀ b ∈ B, ∀ c ∈ B, ¬q ∣ b + c) :
    (#B : ℝ) ^ 2 ≤ ∑ k ∈ (range q).erase 0, ‖wv B (k / q)‖ ^ 2 := by
  let z := Complex.exp (2 * π * Complex.I / q)
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hch (b k : ℕ) : ph b ((k : ℝ) / q) = (z ^ b) ^ k := by
    simp only [ph, fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_natCast, z, ← Complex.exp_nat_mul]
    congr 1; ring
  have hzr b c (hn' : ¬q ∣ b + c) : ∑ k ∈ range q, ph b ((k : ℝ) / q) * ph c ((k : ℝ) / q) = 0 := by
    simp_rw [hch, ← mul_pow, ← pow_add]
    have hp : (z ^ (b + c)) ^ q = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hg := geom_sum_mul (z ^ (b + c)) q; rw [hp, sub_self, mul_eq_zero] at hg
    exact hg.resolve_right (sub_ne_zero.2 (mt (hz.pow_eq_one_iff_dvd _).1 hn'))
  have hs : ∑ k ∈ range q, wv B ((k : ℝ) / q) ^ 2 = 0 := by
    simp only [wv, sq, sum_mul, mul_sum]; rw [sum_comm]
    exact sum_eq_zero fun b hb => by rw [sum_comm]; exact sum_eq_zero fun c hc => hzr c b (hn c hc b hb)
  have hadd := sum_erase_add (range q) (fun k : ℕ => wv B ((k : ℝ) / q) ^ 2) (by simpa using hq : 0 ∈ range q)
  rw [hs, show wv B ((0 : ℕ) / (q : ℝ)) = (#B : ℂ) by simp [wv, ph]] at hadd
  have heq := congrArg norm (eq_neg_of_add_eq_zero_left hadd)
  simp only [norm_neg, norm_pow, Complex.norm_natCast] at heq; rw [← heq]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_pow _ _)

private lemma pc (b : ℕ) : Continuous (ph b) := (fourier (T := 1) (b : ℤ)).continuous.comp (AddCircle.continuous_mk' 1)

private lemma pv (B : Finset ℕ) (u : ℕ → ℂ) : (∫ x : ℝ in 0..1, ‖∑ b ∈ B, u b * ph b x‖ ^ 2) = ∑ b ∈ B, ‖u b‖ ^ 2 := by
  let tm b c x := (conj (u b) * u c) * (conj (ph b x) * ph c x)
  have ht b c : Continuous (tm b c) := continuous_const.mul ((Complex.continuous_conj.comp (pc b)).mul (pc c))
  have hex x : ((‖∑ b ∈ B, u b * ph b x‖ ^ 2 : ℝ) : ℂ) = ∑ b ∈ B, ∑ c ∈ B, tm b c x := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_; rw [map_mul, mul_sum]; exact sum_congr rfl fun c _ => by dsimp [tm]; ring
  have po b c : (∫ x : ℝ in 0..1, conj (ph b x) * ph c x) = if b = c then 1 else 0 := by
    have h := congrFun (fourierCoeff_fourier (T := 1) (c : ℤ)) (b : ℤ); rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
    simpa only [zero_add, div_one, one_smul, smul_eq_mul, fourier_neg, Pi.single_apply, Int.natCast_inj, eq_comm, ph] using h
  apply Complex.ofReal_injective; rw [← integral_ofReal]; simp_rw [hex]
  rw [integral_finsetSum fun b _ => (continuous_finsetSum B fun c _ => ht b c).intervalIntegrable _ _]; push_cast
  refine sum_congr rfl fun b hb => ?_
  rw [integral_finsetSum fun c _ => (ht b c).intervalIntegrable _ _]
  simp only [tm, intervalIntegral.integral_const_mul, po, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq B b (fun c => conj (u b) * u c), if_pos hb, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

private lemma si {F G : ℝ → ℂ} (hF : ∀ x, HasDerivAt F (G x) x) (hG : Continuous G) (a L : ℝ) (hL : 0 < L) :
    ‖F a‖ ^ 2 ≤ ∫ x in a..a + L, (2 / L) * ‖F x‖ ^ 2 + L * ‖G x‖ ^ 2 := by
  have hcF : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have e : ∫ x in a..a + L, 1 * ‖F x‖ ^ 2 + (x - (a + L)) * (2 * inner ℝ (F x) (G x)) = L * ‖F a‖ ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => ((hasDerivAt_id' x).sub_const (a + L)).mul (hF x).norm_sq) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [Pi.mul_apply]; ring
  refine le_of_mul_le_mul_left ?_ hL; rw [← intervalIntegral.integral_const_mul, ← e]
  refine integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
  have := (neg_le_abs (inner ℝ (F x) (G x))).trans (abs_real_inner_le_norm _ _)
  nlinarith [(by rw [← mul_assoc, mul_div_cancel₀ _ hL.ne'] : L * (2 / L * ‖F x‖ ^ 2) = 2 * ‖F x‖ ^ 2),
    sq_nonneg (‖F x‖ - L * ‖G x‖), mul_nonneg (sub_nonneg.2 hx.2) (by linarith : 0 ≤ ‖F x‖ * ‖G x‖ + inner ℝ (F x) (G x)),
    mul_nonneg (sub_nonneg.2 hx.1) (by positivity : 0 ≤ ‖F x‖ * ‖G x‖)]

private lemma sp {Q q r k j : ℕ} (hq : q ≤ Q) (hr : r ≤ Q) (hk : 0 < k ∧ k < q) (hj : 0 < j ∧ j < r)
    (hc : q ≠ r → q.Coprime r) (hne : q ≠ r ∨ k ≠ j) :
    (k : ℝ) / q + 1 / (Q : ℝ) ^ 2 ≤ (j : ℝ) / r ∨ (j : ℝ) / r + 1 / (Q : ℝ) ^ 2 ≤ (k : ℝ) / q := by
  have hdiff : k * r ≠ j * q := fun he => by
    by_cases e : q = r
    · subst r; exact hne.elim (· rfl) (· (Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) he))
    · exact (Nat.le_of_dvd hk.1 ((hc e).dvd_of_dvd_mul_right (he ▸ dvd_mul_left q j))).not_gt hk.2
  have qpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have rpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrec := one_div_le_one_div_of_le (mul_pos qpos rpos) (by rw [sq]; exact_mod_cast Nat.mul_le_mul hq hr : (q : ℝ) * r ≤ Q ^ 2)
  rcases lt_or_gt_of_ne hdiff with h | h
  · left; have : (k : ℝ) * r + 1 ≤ (j : ℝ) * q := by exact_mod_cast h
    have : (k : ℝ) / q + 1 / ((q : ℝ) * r) ≤ (j : ℝ) / r := by field_simp; linarith
    linarith
  · right; have : (j : ℝ) * q + 1 ≤ (k : ℝ) * r := by exact_mod_cast h
    have : (j : ℝ) / r + 1 / ((q : ℝ) * r) ≤ (k : ℝ) / q := by field_simp; linarith
    linarith

private lemma cp (Q : ℕ) (D B : Finset ℕ) (hQ : 0 < Q) (hD : ∀ d ∈ D, 2 < d ∧ d ≤ Q) (hB : ∀ b ∈ B, Q < b ∧ b ≤ Q ^ 2)
    (hcop : (D : Set ℕ).Pairwise Nat.Coprime) (hn : ∀ d ∈ D, ∀ b ∈ B, ∀ c ∈ B, ¬d ∣ b + c) :
    #D * #B ^ 2 ≤ 100 * Q ^ 2 * #B := by
  classical
  let N : ℝ := (Q : ℝ) ^ 2; let L := 1 / N; have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := one_div_pos.2 hN
  let u (b : ℕ) : ℂ := 2 * π * Complex.I * b; let G x := ∑ b ∈ B, u b * ph b x
  have hG : Continuous G := continuous_finsetSum B fun b _ => continuous_const.mul (pc b)
  have hF x : HasDerivAt (wv B) (G x) x := HasDerivAt.fun_sum fun b _ => by
    change HasDerivAt (fun y : ℝ => fourier (b : ℤ) (y : AddCircle (1 : ℝ))) (u b * ph b x) x
    simpa only [ph, u, Int.cast_natCast, Complex.ofReal_one, div_one] using hasDerivAt_fourier 1 (b : ℤ) x
  let W x := (2 / L) * ‖wv B x‖ ^ 2 + L * ‖G x‖ ^ 2
  have hcF : Continuous (wv B) := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hcW : Continuous W := (continuous_const.mul (hcF.norm.pow 2)).add (continuous_const.mul (hG.norm.pow 2))
  let K q := (Finset.range q).erase 0; let S := D.sigma K
  let th (p : (q : ℕ) × ℕ) : ℝ := p.2 / p.1; let J p := Ioc (th p) (th p + L)
  have mem {p} (hp : p ∈ S) : p.1 ∈ D ∧ (0 < p.2 ∧ p.2 < p.1) := by simpa [S, K, Nat.pos_iff_ne_zero] using hp
  have hdis : (S : Set _).Pairwise (Function.onFun Disjoint J) := fun p hp r hr hne => by
    have hne' : p.1 ≠ r.1 ∨ p.2 ≠ r.2 := by by_contra! he; exact hne (Sigma.ext he.1 (heq_of_eq he.2))
    have sep := sp (hD _ (mem hp).1).2 (hD _ (mem hr).1).2 (mem hp).2 (mem hr).2 (fun e => hcop (mem hp).1 (mem hr).1 e) hne'
    refine disjoint_left.2 fun x hx hy => ?_
    change th p < x ∧ x ≤ th p + L at hx; change th r < x ∧ x ≤ th r + L at hy; change th p + L ≤ th r ∨ th r + L ≤ th p at sep
    rcases sep with h | h <;> linarith only [hx.1, hx.2, hy.1, hy.2, h]
  have hunion : (⋃ p ∈ S, J p) ⊆ Ioc 0 1 := fun x hx => by
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    have hlo : 0 ≤ th p := by dsimp [th]; positivity
    have hq' : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by have := (mem hp).2; omega)
    have hr := one_div_le_one_div_of_le hq' (by exact_mod_cast ((hD _ (mem hp).1).2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) Q)) : (p.1 : ℝ) ≤ Q ^ 2)
    have h1 : (p.2 : ℝ) / p.1 + 1 / p.1 ≤ 1 := by rw [← add_div]; exact (div_le_one hq').2 (by exact_mod_cast (mem hp).2.2)
    exact ⟨hlo.trans_lt hx.1, hx.2.trans (by dsimp [th, L, N]; linarith)⟩
  have htot : ∑ p ∈ S, ‖wv B (th p)‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, W x := by
    calc _ ≤ ∑ p ∈ S, ∫ x in J p, W x := sum_le_sum fun p _ => by
            simpa only [integral_of_le (show th p ≤ th p + L by linarith only [hL])] using si hF hG (th p) L hL
      _ = ∫ x in ⋃ p ∈ S, J p, W x := (integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hdis fun _ _ => (hcW.intervalIntegrable _ _).1).symm
      _ ≤ _ := by rw [integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact setIntegral_mono_set (hcW.intervalIntegrable 0 1).1 (Filter.Eventually.of_forall fun _ => by dsimp [W]; positivity) (Filter.Eventually.of_forall hunion)
  have hmass : (∫ x in (0 : ℝ)..1, ‖wv B x‖ ^ 2) = #B := by simpa only [one_mul, wv, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using pv B fun _ => 1
  have hder : (∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2) ≤ (#B : ℝ) * (8 * N) ^ 2 := by
    rw [show (∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2) = _ from pv B u]
    refine (sum_le_sum fun b hb => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have hb' : (b : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (hB b hb).2
    have hh : ‖u b‖ ≤ 8 * N := by
      simp only [u, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast]
      nlinarith only [hb', mul_nonneg (show 0 ≤ (b : ℝ) by positivity) (sub_pos.2 pi_lt_four).le]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hup : (∫ x in (0 : ℝ)..1, W x) ≤ 100 * N * #B := by
    dsimp only [W]
    rw [integral_add (f := fun x => (2 / L) * ‖wv B x‖ ^ 2) (g := fun x => L * ‖G x‖ ^ 2)
      ((continuous_const.mul (hcF.norm.pow 2)).intervalIntegrable _ _) ((continuous_const.mul (hG.norm.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmass]
    dsimp only [L]; field_simp; nlinarith only [hder, mul_nonneg (sq_nonneg N) (Nat.cast_nonneg (α := ℝ) #B)]
  have hlo : (#D : ℝ) * (#B : ℝ) ^ 2 ≤ ∑ p ∈ S, ‖wv B (th p)‖ ^ 2 := by
    rw [← sum_sigma' D K fun q k => ‖wv B ((k : ℝ) / q)‖ ^ 2]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := D) fun q hq => me B q (by have := (hD q hq).1; omega) (hn q hq)
  exact_mod_cast (hlo.trans (htot.trans hup) : _ ≤ 100 * (Q : ℝ) ^ 2 * #B)

theorem OMA.solution : type_of% @Erdos12.erdos_12.variants.schoen := fun A hA hcop => by
  classical
  refine ⟨102, by norm_num, infinite_iff_exists_gt.2 fun M => ?_⟩
  have cs a b : (A ∩ Set.Icc 1 b).ncard ≤ a + #((Finset.Ioc a b).filter (· ∈ A)) := by
    have h : A ∩ Set.Icc 1 b ⊆ ↑(Finset.Icc 1 a ∪ (Finset.Ioc a b).filter (· ∈ A)) := fun x ⟨hA, hl, hr⟩ =>
      if hx : x ≤ a then mem_union_left _ (Finset.mem_Icc.2 ⟨hl, hx⟩) else mem_union_right _ (mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hr⟩, hA⟩)
    have hh := ncard_le_ncard h; rw [ncard_coe_finset] at hh; simpa [Nat.card_Icc] using hh.trans (card_union_le _ _)
  obtain ⟨t, ht⟩ : ∃ t, M + 2 ≤ t := ⟨_, le_rfl⟩
  let D := (Finset.Ioc 2 (t ^ 3)).filter (· ∈ A); let B := (Finset.Ioc (t ^ 3) (t ^ 6)).filter (· ∈ A)
  have hd {d} (h : d ∈ D) : (2 < d ∧ d ≤ t ^ 3) ∧ d ∈ A := by simpa [D] using h
  have hb {b} (h : b ∈ B) : (t ^ 3 < b ∧ b ≤ t ^ 6) ∧ b ∈ A := by simpa [B] using h
  have hs := cp (t ^ 3) D B (pow_pos (by omega) _) (fun d h => (hd h).1) (fun b h => ⟨(hb h).1.1, by simpa [← pow_mul] using (hb h).1.2⟩)
    (fun d hd' e he' hne => hcop (hd hd').2 (hd he').2 hne) fun d hd' b hb' c hc' hdiv => by
      obtain ⟨⟨hd2, hdQ⟩, hdA⟩ := hd hd'; obtain ⟨⟨hbQ, _⟩, hbA⟩ := hb hb'; obtain ⟨⟨hcQ, _⟩, hcA⟩ := hb hc'
      have hdb := hdQ.trans_lt hbQ; obtain rfl := hA.2 d hdA b hbA c hcA hdiv hdb (hdQ.trans_lt hcQ)
      exact (Nat.le_of_dvd (by decide : 0 < 2) ((hcop hdA hbA hdb.ne).dvd_of_dvd_mul_right (show d ∣ 2 * b by simpa [two_mul] using hdiv))).not_gt hd2
  obtain ⟨s, hs', h⟩ : ∃ s, M < s ∧ (A ∩ Set.Icc 1 (s ^ 3)).ncard ≤ 102 * s ^ 2 := by
    by_cases h : #D ≤ 100 * t ^ 2
    · have := cs 2 (t ^ 3); exact ⟨t, by omega, by nlinarith⟩
    · have := cs (t ^ 3) (t ^ 6)
      have hB : #B ≤ t ^ 4 := by by_contra! h'; nlinarith [Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge h) h', Nat.zero_lt_of_lt h']
      refine ⟨t ^ 2, by nlinarith, ?_⟩; rw [← pow_mul]; nlinarith [Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 3 ≤ 4)]
  refine ⟨s ^ 3, ?_, hs'.trans_le (Nat.le_self_pow (by decide) s)⟩
  show (_ : ℝ) ≤ _; rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num; exact_mod_cast h

end
