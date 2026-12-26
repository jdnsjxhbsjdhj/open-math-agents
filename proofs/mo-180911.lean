import OMAStatements.S_mo_180911

open OMA.S_mo_180911
open MvPolynomial

namespace Work180911

variable {K : Type} [Field K]

noncomputable def W (d : Fin 10 →₀ ℕ) : Fin 4 →₀ ℕ :=
  d.sum fun a n => n • (Finsupp.single (pair a).1 1 + Finsupp.single (pair a).2 1)

lemma phi_monomial (d : Fin 10 →₀ ℕ) (c : K) : phi K (monomial d c) = monomial (W d) c := by
  have hX : ∀ a : Fin 10, (X (pair a).1 * X (pair a).2 : MvPolynomial (Fin 4) K)
      = monomial (Finsupp.single (pair a).1 1 + Finsupp.single (pair a).2 1) 1 := by
    intro a
    rw [X, X, monomial_mul, one_mul]
  unfold phi W
  rw [aeval_monomial, algebraMap_eq]
  simp only [hX, monomial_pow, one_pow, Finsupp.sum, Finsupp.prod]
  rw [← monomial_sum_one, C_mul_monomial, mul_one]

lemma W_add (d e : Fin 10 →₀ ℕ) : W (d + e) = W d + W e := by
  unfold W
  exact Finsupp.sum_add_index' (fun a => zero_nsmul _) (fun a m n => add_nsmul _ m n)

lemma W_single (a : Fin 10) :
    W (Finsupp.single a 1) = Finsupp.single (pair a).1 1 + Finsupp.single (pair a).2 1 := by
  unfold W
  rw [Finsupp.sum_single_index]
  · rw [one_nsmul]
  · simp

lemma W_degree (d : Fin 10 →₀ ℕ) : (W d).degree = 2 * d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => simp [W]
  | add f g hf hg => rw [W_add, map_add, map_add, hf, hg, mul_add]
  | single a n =>
    unfold W
    rw [Finsupp.sum_single_index]
    · rw [map_nsmul, map_add, Finsupp.degree_single,
        Finsupp.degree_single, Finsupp.degree_single, smul_eq_mul, mul_comm]
    · simp

lemma small (d : Fin 10 →₀ ℕ) (h : d.degree ≤ 1) : d = 0 ∨ ∃ a, d = Finsupp.single a 1 := by
  by_cases h0 : d = 0
  · exact Or.inl h0
  right
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 h0
  simp only [Finsupp.coe_zero, Pi.zero_apply] at ha
  have hle : Finsupp.single a 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha)
  have e : d - Finsupp.single a 1 + Finsupp.single a 1 = d := tsub_add_cancel_of_le hle
  have e2 := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single] at e2
  have e3 : (d - Finsupp.single a 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at e3
  rw [e3, zero_add] at e
  exact ⟨a, e.symm⟩

lemma pair_inj (a b : Fin 10)
    (h : (Finsupp.single (pair b).1 1 + Finsupp.single (pair b).2 1 : Fin 4 →₀ ℕ)
      = Finsupp.single (pair a).1 1 + Finsupp.single (pair a).2 1) : b = a := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  have h3 := DFunLike.congr_fun h 3
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (simp [pair] at h0 h1 h2 h3)

lemma low (g : MvPolynomial (Fin 10) K) (hg : phi K g = 0) (d : Fin 10 →₀ ℕ) (hd : d.degree ≤ 1) :
    coeff d g = 0 := by
  classical
  have uniq : ∀ e : Fin 10 →₀ ℕ, W e = W d → e = d := by
    intro e he
    have hdeg := congrArg Finsupp.degree he
    rw [W_degree, W_degree] at hdeg
    have hed : e.degree = d.degree := by omega
    rcases small d hd with h | ⟨a, ha⟩
    · rw [h, map_zero] at hed
      rw [h]
      exact (Finsupp.degree_eq_zero_iff e).1 hed
    · rcases small e (hed ▸ hd) with h' | ⟨b, hb⟩
      · rw [h', ha, map_zero, Finsupp.degree_single] at hed
        exact absurd hed (by omega)
      · rw [hb, ha, W_single, W_single] at he
        rw [hb, ha, pair_inj a b he]
  have hsum : phi K g = ∑ e ∈ g.support, monomial (W e) (coeff e g) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun e _ => phi_monomial e _)
  have h := congrArg (coeff (W d)) (hsum.symm.trans hg)
  rw [coeff_sum, coeff_zero] at h
  rw [Finset.sum_eq_single d] at h
  · simpa using h
  · intro e _ hne
    rw [coeff_monomial, if_neg (fun he => hne (uniq e he))]
  · intro hn
    rw [notMem_support_iff.1 hn]
    simp

lemma mul_quad (s g : MvPolynomial (Fin 10) K) (hg : phi K g = 0) (m : Fin 10 →₀ ℕ)
    (hm : m.degree = 2) : coeff m (s * g) = constantCoeff s * coeff m g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, m)]
  · rfl
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    change x + y = m at hxy
    change coeff x s * coeff y g = 0
    have hx : x ≠ 0 := by
      intro h
      apply hne
      rw [h, zero_add] at hxy
      rw [h, hxy]
    have hxd : x.degree ≠ 0 := fun h => hx ((Finsupp.degree_eq_zero_iff x).1 h)
    have hsum := congrArg Finsupp.degree hxy
    rw [map_add] at hsum
    rw [low g hg y (by omega), mul_zero]
  · intro h
    exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]) h

def A : Fin 20 → Fin 10 := ![1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 6, 6, 6, 8]
def B : Fin 20 → Fin 10 := ![1, 2, 3, 2, 3, 4, 5, 6, 3, 4, 5, 6, 7, 8, 5, 6, 6, 7, 8, 8]
def C' : Fin 20 → Fin 10 := ![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 2, 2, 4, 4, 4, 5, 5, 7]
def D : Fin 20 → Fin 10 := ![4, 5, 6, 7, 8, 5, 7, 8, 9, 6, 8, 9, 8, 9, 7, 8, 9, 8, 9, 9]

noncomputable def m (k : Fin 20) : Fin 10 →₀ ℕ :=
  Finsupp.single (A k) 1 + Finsupp.single (B k) 1

noncomputable def bin (k : Fin 20) : MvPolynomial (Fin 10) K :=
  X (A k) * X (B k) - X (C' k) * X (D k)

lemma bin_ker (k : Fin 20) : phi K (bin k) = 0 := by
  unfold bin phi
  rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X]
  fin_cases k <;> simp [A, B, C', D, pair] <;> ring

lemma m_eq (j k : Fin 20) :
    (Finsupp.single (A j) 1 + Finsupp.single (B j) 1 : Fin 10 →₀ ℕ) = m k ↔ j = k := by
  constructor
  · intro h
    have key : ∀ j k : Fin 20,
        (∀ x : Fin 10, ((if A j = x then 1 else 0) + (if B j = x then 1 else 0) : ℕ)
          = (if A k = x then 1 else 0) + (if B k = x then 1 else 0)) → j = k := by decide
    refine key j k (fun x => ?_)
    have := DFunLike.congr_fun h x
    simpa only [m, Finsupp.add_apply, Finsupp.single_apply] using this
  · rintro rfl; rfl

lemma m_ne (j k : Fin 20) :
    (Finsupp.single (C' j) 1 + Finsupp.single (D j) 1 : Fin 10 →₀ ℕ) ≠ m k := by
  intro h
  have key : ∀ j k : Fin 20,
      ¬ (∀ x : Fin 10, ((if C' j = x then 1 else 0) + (if D j = x then 1 else 0) : ℕ)
        = (if A k = x then 1 else 0) + (if B k = x then 1 else 0)) := by decide
  refine key j k (fun x => ?_)
  have := DFunLike.congr_fun h x
  simpa only [m, Finsupp.add_apply, Finsupp.single_apply] using this

lemma coeff_bin (j k : Fin 20) : coeff (m k) (bin j : MvPolynomial (Fin 10) K)
    = if j = k then 1 else 0 := by
  classical
  have hX : ∀ a b : Fin 10, (X a * X b : MvPolynomial (Fin 10) K)
      = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    intro a b
    rw [X, X, monomial_mul, one_mul]
  unfold bin
  rw [hX, hX, coeff_sub, coeff_monomial, coeff_monomial, if_neg (m_ne j k), sub_zero]
  simp only [m_eq]

lemma many (r : ℕ) (g : Fin r → MvPolynomial (Fin 10) K) (hg : ∀ i, phi K (g i) = 0)
    (hgen : ∀ h, phi K h = 0 → ∃ s, constantCoeff s ≠ 0 ∧ s * h ∈ Ideal.span (Set.range g)) :
    20 ≤ r := by
  classical
  set v : Fin r → (Fin 20 → K) := fun i k => coeff (m k) (g i) with hv
  have hm : ∀ k, (m k).degree = 2 := by
    intro k
    rw [m, map_add, Finsupp.degree_single, Finsupp.degree_single]
  have htop : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← (Pi.basisFun K (Fin 20)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨s, hs, hmem⟩ := hgen (bin j) (bin_ker j)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    have hvec : constantCoeff s • (Pi.basisFun K (Fin 20) j)
        = ∑ i, constantCoeff (c i) • v i := by
      funext k
      have h := congrArg (coeff (m k)) hc
      rw [coeff_sum, mul_quad s (bin j) (bin_ker j) _ (hm k), coeff_bin] at h
      rw [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
      simp only [eq_comm (a := k)]
      rw [← h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_quad (c i) (g i) (hg i) _ (hm k)]
      rfl
    have hin : constantCoeff s • (Pi.basisFun K (Fin 20) j) ∈ Submodule.span K (Set.range v) := by
      rw [hvec]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact (Submodule.smul_mem_iff _ hs).1 hin
  have h1 := finrank_range_le_card (R := K) v
  unfold Set.finrank at h1
  rw [top_le_iff.1 htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
  exact h1

lemma neg_monomial (d : Fin 4 →₀ ℕ) (c : K) :
    aeval (fun i => -X i : Fin 4 → MvPolynomial (Fin 4) K) (monomial d c)
      = monomial d ((-1) ^ d.degree * c) := by
  rw [aeval_monomial, algebraMap_eq]
  have e : (d.prod fun i n => (-X i : MvPolynomial (Fin 4) K) ^ n)
      = (-1) ^ d.degree * d.prod fun i n => (X i : MvPolynomial (Fin 4) K) ^ n := by
    rw [Finsupp.degree_apply]
    unfold Finsupp.prod
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => neg_pow _ _)
  rw [e, monomial_eq (a := (-1) ^ d.degree * c), C_mul, C_pow, C_neg, C_1]
  ring

lemma coeff_neg_aeval (p : MvPolynomial (Fin 4) K) (d : Fin 4 →₀ ℕ) :
    coeff d (aeval (fun i => -X i : Fin 4 → MvPolynomial (Fin 4) K) p)
      = (-1) ^ d.degree * coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [neg_monomial, coeff_monomial, coeff_monomial]
    split
    · next h => rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

lemma quad_mem (i j : Fin 4) : (X i * X j : MvPolynomial (Fin 4) K) ∈ (phi K).range := by
  have h : ∀ a : Fin 10, (X (pair a).1 * X (pair a).2 : MvPolynomial (Fin 4) K) ∈ (phi K).range := by
    intro a
    exact ⟨X a, by simp [phi]⟩
  have key : ∀ i j : Fin 4, ∃ a, pair a = (i, j) ∨ pair a = (j, i) := by decide
  obtain ⟨a, ha | ha⟩ := key i j
  · have := h a
    rwa [ha] at this
  · have := h a
    rw [ha] at this
    rwa [mul_comm]

lemma even_mem (n : ℕ) : ∀ d : Fin 4 →₀ ℕ, d.degree = 2 * n →
    (monomial d (1 : K)) ∈ (phi K).range := by
  induction n with
  | zero =>
    intro d hd
    rw [mul_zero, Finsupp.degree_eq_zero_iff] at hd
    rw [hd, monomial_zero', C_1]
    exact one_mem _
  | succ n ih =>
    intro d hd
    have peel : ∀ e : Fin 4 →₀ ℕ, e.degree ≠ 0 →
        ∃ i e', e = Finsupp.single i 1 + e' ∧ e.degree = e'.degree + 1 := by
      intro e he
      have h0 : e ≠ 0 := fun h => he (by rw [h, map_zero])
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
      have e1 : e = Finsupp.single i 1 + (e - Finsupp.single i 1) :=
        (add_tsub_cancel_of_le hle).symm
      refine ⟨i, _, e1, ?_⟩
      conv_lhs => rw [e1]
      rw [map_add, Finsupp.degree_single, add_comm]
    obtain ⟨i, d1, h1, g1⟩ := peel d (by omega)
    obtain ⟨j, d2, h2, g2⟩ := peel d1 (by omega)
    have h3 : (monomial d (1 : K)) = (X i * X j) * monomial d2 1 := by
      rw [X, X, monomial_mul, monomial_mul, one_mul, one_mul, add_assoc, ← h2, ← h1]
    rw [h3]
    exact mul_mem (quad_mem i j) (ih d2 (by omega))

lemma range_iff (h2 : (2 : K) ≠ 0) (p : MvPolynomial (Fin 4) K) :
    p ∈ (phi K).range ↔ aeval (fun i => -X i : Fin 4 → MvPolynomial (Fin 4) K) p = p := by
  constructor
  · rintro ⟨q, rfl⟩
    have e : (aeval (fun i => -X i : Fin 4 → MvPolynomial (Fin 4) K)).comp (phi K) = phi K := by
      apply MvPolynomial.algHom_ext
      intro a
      simp [phi]
    exact AlgHom.congr_fun e q
  · intro h
    rw [p.as_sum]
    refine sum_mem (fun d hd => ?_)
    have hc : coeff d p ≠ 0 := mem_support_iff.1 hd
    have heven : Even d.degree := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have := coeff_neg_aeval p d
      rw [h, hodd.neg_one_pow, neg_one_mul] at this
      have : (2 : K) * coeff d p = 0 := by linear_combination this
      exact (mul_ne_zero h2 hc) this
    obtain ⟨n, hn⟩ := heven
    have hm := even_mem (K := K) n d (by omega)
    have e : monomial d (coeff d p) = C (coeff d p) * monomial d 1 := by
      rw [C_mul_monomial, mul_one]
    rw [e]
    exact mul_mem ((phi K).range.algebraMap_mem _) hm

lemma dim : ringKrullDim (phi K).range = 4 := by
  have hint : Algebra.IsIntegral (phi K).range (MvPolynomial (Fin 4) K) := by
    refine ⟨fun p => ?_⟩
    have hX : ∀ i : Fin 4, IsIntegral (phi K).range (X i : MvPolynomial (Fin 4) K) := by
      intro i
      refine IsIntegral.of_pow (n := 2) two_pos ?_
      have hm : (X i : MvPolynomial (Fin 4) K) ^ 2 ∈ (phi K).range := by
        rw [sq]; exact quad_mem i i
      exact isIntegral_algebraMap (x := (⟨_, hm⟩ : (phi K).range))
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact isIntegral_algebraMap (x := (⟨C a, (phi K).range.algebraMap_mem a⟩ : (phi K).range))
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp => exact hp.mul (hX i)
  have h4 : ringKrullDim (MvPolynomial (Fin 4) K) = 4 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  have hinj : Function.Injective (algebraMap (phi K).range (MvPolynomial (Fin 4) K)) :=
    Subtype.val_injective
  rw [← h4]
  have hcomap : RingHom.ker (algebraMap (phi K).range (MvPolynomial (Fin 4) K)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 hinj
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    refine iSup_le (fun l => ?_)
    obtain ⟨P, -, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (S := MvPolynomial (Fin 4) K) l.head.asIdeal ⊥ (by
        change RingHom.ker (algebraMap (phi K).range (MvPolynomial (Fin 4) K)) ≤ _
        rw [hcomap]; exact bot_le)
    haveI := hP
    haveI : P.LiesOver l.head.asIdeal := ⟨hPc.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact le_iSup (fun p : LTSeries (PrimeSpectrum (MvPolynomial (Fin 4) K)) =>
      ((p.length : ℕ∞) : WithBot ℕ∞)) L
  · refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (phi K).range (MvPolynomial (Fin 4) K))) ?_
    intro p q h
    have h' : p.asIdeal < q.asIdeal := h
    exact Ideal.IsIntegral.comap_lt_comap h'

end Work180911

theorem OMA.solution : type_of% @OMA.S_mo_180911.main := by
  intro K _ h2
  exact ⟨Work180911.range_iff h2, Work180911.many, Work180911.dim⟩
