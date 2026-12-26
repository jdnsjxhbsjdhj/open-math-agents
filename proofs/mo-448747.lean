import OMAStatements.S_mo_448747

open MvPolynomial OMA.S_mo_448747

namespace O270M448747

variable {N : ℕ}

lemma esymm_eq_zero_of_lt (R : Type) [CommRing R] (n : ℕ) (h : N < n) :
    esymm (Fin N) R n = 0 := by
  unfold esymm
  rw [Finset.powersetCard_eq_empty.2 (by simpa using h)]
  simp

lemma cc_esymm (R : Type) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    constantCoeff (esymm (Fin N) R k) = 0 := by
  unfold esymm
  rw [map_sum]
  refine Finset.sum_eq_zero (fun t ht => ?_)
  rw [map_prod]
  have hne : t.Nonempty := by
    rw [Finset.mem_powersetCard] at ht
    exact Finset.card_pos.1 (by omega)
  obtain ⟨a, ha⟩ := hne
  exact Finset.prod_eq_zero ha (by simp)

lemma cc_psum (R : Type) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    constantCoeff (psum (Fin N) R k) = 0 := by
  simp [psum, zero_pow (by omega : k ≠ 0)]

lemma cc_aeval {R : Type} [CommRing R] {M : ℕ} (g : Fin M → MvPolynomial (Fin N) R)
    (hg : ∀ j, constantCoeff (g j) = 0) (f : MvPolynomial (Fin M) R) :
    constantCoeff (aeval g f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hg, constantCoeff_X]

lemma chernEval_injective (R : Type) [CommRing R] : Function.Injective (chernEval R N) := by
  intro P Q h
  apply esymmAlgHom_injective (σ := Fin N) R (n := N) (by simp)
  apply Subtype.ext
  rw [esymmAlgHom_apply, esymmAlgHom_apply]
  exact h

lemma chernEval_surj (R : Type) [CommRing R] (f : MvPolynomial (Fin N) R) (hf : f.IsSymmetric) :
    ∃ Q, chernEval R N Q = f := by
  obtain ⟨Q, hQ⟩ := esymmAlgHom_surjective (σ := Fin N) R (n := N) (by simp)
    ⟨f, (mem_symmetricSubalgebra f).2 hf⟩
  refine ⟨Q, ?_⟩
  have := congrArg Subtype.val hQ
  rw [esymmAlgHom_apply] at this
  exact this

lemma totalPower_sym (R : Type) [CommRing R] (p : ℕ) (f : MvPolynomial (Fin N) R)
    (hf : f.IsSymmetric) : (totalPower R p N f).IsSymmetric := by
  intro e
  have h1 : (rename e).comp (totalPower R p N) = (totalPower R p N).comp (rename e) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [totalPower]
  have := congrArg (fun F => F f) h1
  simp only [AlgHom.comp_apply] at this
  rw [this, hf e]

lemma cc_totalPower (R : Type) [CommRing R] (p : ℕ) (hp : 1 ≤ p) (f : MvPolynomial (Fin N) R) :
    constantCoeff (totalPower R p N f) = constantCoeff f := by
  unfold totalPower
  apply cc_aeval
  intro j
  simp [zero_pow (by omega : p ≠ 0)]

/-- f is positive degree symmetric -/
def Pos (f : MvPolynomial (Fin N) ℤ) : Prop := f.IsSymmetric ∧ constantCoeff f = 0

lemma pos_esymm (k : ℕ) (hk : 1 ≤ k) : Pos (esymm (Fin N) ℤ k) :=
  ⟨esymm_isSymmetric _ _ _, cc_esymm ℤ k hk⟩

lemma pos_psum (k : ℕ) (hk : 1 ≤ k) : Pos (psum (Fin N) ℤ k) :=
  ⟨psum_isSymmetric _ _ _, cc_psum ℤ k hk⟩

lemma pos_sign (a : ℕ) (f : MvPolynomial (Fin N) ℤ) (hf : Pos f) : Pos ((-1) ^ a * f) := by
  refine ⟨IsSymmetric.mul (fun e => by simp) hf.1, ?_⟩
  simp [hf.2]

lemma pos_tp (p : ℕ) (hp : 1 ≤ p) (f : MvPolynomial (Fin N) ℤ) (hf : Pos f) :
    Pos (totalPower ℤ p N f) :=
  ⟨totalPower_sym ℤ p f hf.1, by rw [cc_totalPower ℤ p hp, hf.2]⟩

/-- f has Chern class expression whose c_(j+1) coefficient is c -/
def HL (j : Fin N) (f : MvPolynomial (Fin N) ℤ) (c : ℤ) : Prop :=
  ∃ Q, chernEval ℤ N Q = f ∧ Q.coeff (Finsupp.single j 1) = c

lemma HL_unique {j : Fin N} {f : MvPolynomial (Fin N) ℤ} {c d : ℤ} (h1 : HL j f c)
    (h2 : HL j f d) : c = d := by
  obtain ⟨Q1, e1, c1⟩ := h1
  obtain ⟨Q2, e2, c2⟩ := h2
  have : Q1 = Q2 := chernEval_injective ℤ (e1.trans e2.symm)
  rw [← c1, ← c2, this]

lemma HL_exists (j : Fin N) (f : MvPolynomial (Fin N) ℤ) (hf : f.IsSymmetric) :
    ∃ c, HL j f c := by
  obtain ⟨Q, hQ⟩ := chernEval_surj ℤ f hf
  exact ⟨_, Q, hQ, rfl⟩

lemma HL_add {j : Fin N} {f g : MvPolynomial (Fin N) ℤ} {c d : ℤ} (h1 : HL j f c)
    (h2 : HL j g d) : HL j (f + g) (c + d) := by
  obtain ⟨Q1, e1, c1⟩ := h1
  obtain ⟨Q2, e2, c2⟩ := h2
  exact ⟨Q1 + Q2, by rw [map_add, e1, e2], by rw [coeff_add, c1, c2]⟩

lemma HL_sub {j : Fin N} {f g : MvPolynomial (Fin N) ℤ} {c d : ℤ} (h1 : HL j f c)
    (h2 : HL j g d) : HL j (f - g) (c - d) := by
  obtain ⟨Q1, e1, c1⟩ := h1
  obtain ⟨Q2, e2, c2⟩ := h2
  exact ⟨Q1 - Q2, by rw [map_sub, e1, e2], by rw [coeff_sub, c1, c2]⟩

lemma HL_zero (j : Fin N) : HL j 0 0 := ⟨0, by simp, by simp⟩

lemma HL_intmul {j : Fin N} {f : MvPolynomial (Fin N) ℤ} {c : ℤ} (z : ℤ) (h : HL j f c) :
    HL j ((z : MvPolynomial (Fin N) ℤ) * f) (z * c) := by
  obtain ⟨Q, e, hc⟩ := h
  refine ⟨C z * Q, ?_, ?_⟩
  · rw [map_mul, e, chernEval, aeval_C]
    simp
  · rw [coeff_C_mul, hc]

lemma HL_sum {j : Fin N} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin N) ℤ) (c : ι → ℤ)
    (h : ∀ x ∈ s, HL j (f x) (c x)) : HL j (∑ x ∈ s, f x) (∑ x ∈ s, c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HL_zero j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact HL_add (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma HL_sum0 {j : Fin N} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin N) ℤ)
    (h : ∀ x ∈ s, HL j (f x) 0) : HL j (∑ x ∈ s, f x) 0 := by
  have := HL_sum s f (fun _ => 0) h
  rwa [Finset.sum_const_zero] at this

lemma HL_mul (j : Fin N) (a b : MvPolynomial (Fin N) ℤ) (ha : Pos a) (hb : Pos b) :
    HL j (a * b) 0 := by
  obtain ⟨Qa, ea⟩ := chernEval_surj ℤ a ha.1
  obtain ⟨Qb, eb⟩ := chernEval_surj ℤ b hb.1
  have hcc : ∀ Q : MvPolynomial (Fin N) ℤ, constantCoeff (chernEval ℤ N Q) = constantCoeff Q :=
    fun Q => cc_aeval _ (fun a => cc_esymm ℤ _ (by omega)) Q
  have ca : constantCoeff Qa = 0 := by rw [← hcc, ea, ha.2]
  have cb : constantCoeff Qb = 0 := by rw [← hcc, eb, hb.2]
  refine ⟨Qa * Qb, by rw [map_mul, ea, eb], ?_⟩
  classical
  rw [coeff_mul]
  rw [Finsupp.antidiagonal_single]
  simp only [Finset.sum_map]
  rw [Finset.Nat.antidiagonal_succ]
  simp [← constantCoeff_eq, ca, cb]

lemma HL_esymm (j : Fin N) (k : ℕ) (hk : 1 ≤ k) :
    HL j (esymm (Fin N) ℤ k) (if (j : ℕ) + 1 = k then 1 else 0) := by
  classical
  by_cases hkN : k ≤ N
  · refine ⟨X ⟨k - 1, by omega⟩, ?_, ?_⟩
    · simp only [chernEval, aeval_X]
      show esymm (Fin N) ℤ (k - 1 + 1) = _
      congr 1
      omega
    · rw [coeff_X]
      by_cases hjk : (j : ℕ) + 1 = k
      · rw [if_pos hjk, if_pos]
        congr 1
        exact Fin.ext (by show k - 1 = (j : ℕ); omega)
      · rw [if_neg hjk, if_neg]
        intro h
        have := Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h
        have h' : k - 1 = (j : ℕ) := congrArg Fin.val this
        omega
  · have hz : esymm (Fin N) ℤ k = 0 := esymm_eq_zero_of_lt ℤ k (by omega)
    rw [hz, if_neg (by omega)]
    exact HL_zero j

/-- Newton: the c_(j+1) coefficient of the power sum p_k. -/
lemma HL_psum (j : Fin N) (k : ℕ) (hk : 1 ≤ k) :
    HL j (psum (Fin N) ℤ k) ((-1) ^ (k + 1) * k * (if (j : ℕ) + 1 = k then 1 else 0)) := by
  rw [psum_eq_mul_esymm_sub_sum (Fin N) ℤ k (by omega)]
  rw [show ((-1 : ℤ) ^ (k + 1) * k * (if (j : ℕ) + 1 = k then 1 else 0)) =
    ((-1) ^ (k + 1) * k) * (if (j : ℕ) + 1 = k then 1 else 0) - 0 by ring]
  refine HL_sub ?_ (HL_sum0 _ _ (fun a ha => ?_))
  · have := HL_intmul ((-1) ^ (k + 1) * k) (HL_esymm j k hk)
    push_cast at this
    exact this
  · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
    exact HL_mul j _ _ (pos_sign a.1 _ (pos_esymm a.1 (by omega))) (pos_psum a.2 (by omega))

lemma tp_psum (p i : ℕ) (hp : 1 ≤ p) :
    totalPower ℤ p N (psum (Fin N) ℤ i) =
      ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℤ) : MvPolynomial (Fin N) ℤ) *
        psum (Fin N) ℤ (i + k * (p - 1)) := by
  simp only [psum, totalPower, map_sum, map_pow, aeval_X]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have he : p * k + (i - k) = i + k * (p - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h1 : (q + 1) * k = k * q + k := by ring
    rw [Nat.add_sub_cancel]
    omega
  rw [← pow_mul, ← pow_add, he]
  push_cast
  ring

theorem integral (p N i k : ℕ) (hp : 2 ≤ p) (hi : 1 ≤ i) (j : Fin N)
    (hj : (j : ℕ) + 1 = i + k * (p - 1)) :
    ∃ c, HL j (totalPower ℤ p N (esymm (Fin N) ℤ i)) c ∧
      (i : ℤ) * c = (-1) ^ (k * (p - 1)) * (i.choose k : ℤ) * ((i + k * (p - 1) : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := HL_exists j _ (totalPower_sym ℤ p _ (esymm_isSymmetric _ _ i))
  refine ⟨c, hc, ?_⟩
  -- Newton at i, pushed through the total power
  have hN := congrArg (totalPower ℤ p N) (psum_eq_mul_esymm_sub_sum (Fin N) ℤ i (by omega))
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at hN
  have hR : HL j (totalPower ℤ p N (psum (Fin N) ℤ i)) ((-1) ^ (i + 1) * i * c - 0) := by
    rw [hN]
    refine HL_sub ?_ (HL_sum0 _ _ (fun a ha => ?_))
    · have := HL_intmul ((-1) ^ (i + 1) * i) hc
      push_cast at this
      exact this
    · rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
      exact HL_mul j _ _ (pos_sign a.1 _ (pos_tp p (by omega) _ (pos_esymm a.1 (by omega))))
        (pos_tp p (by omega) _ (pos_psum a.2 (by omega)))
  rw [tp_psum p i (by omega)] at hR
  have hL : HL j (∑ k ∈ Finset.range (i + 1), ((i.choose k : ℤ) : MvPolynomial (Fin N) ℤ) *
        psum (Fin N) ℤ (i + k * (p - 1)))
      (∑ k' ∈ Finset.range (i + 1), (i.choose k' : ℤ) * ((-1) ^ (i + k' * (p - 1) + 1) *
        ((i + k' * (p - 1) : ℕ) : ℤ) * (if (j : ℕ) + 1 = i + k' * (p - 1) then 1 else 0))) := by
    apply HL_sum
    intro k' _
    exact HL_intmul _ (HL_psum j _ (by omega))
  have hEq := HL_unique hL hR
  rw [sub_zero] at hEq
  rw [Finset.sum_eq_single k] at hEq
  · rw [if_pos hj, mul_one] at hEq
    have hs : ((-1 : ℤ) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨i + 1, rfl⟩
    have ht : ((-1 : ℤ) ^ (i + k * (p - 1) + 1)) = (-1) ^ (i + 1) * (-1) ^ (k * (p - 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [ht] at hEq
    linear_combination (-1 : ℤ) ^ (i + 1) * hEq.symm - ((i : ℤ) * c - (-1) ^ (k * (p - 1)) *
      (i.choose k : ℤ) * ((i + k * (p - 1) : ℕ) : ℤ)) * hs
  · intro k' _ hk'
    rw [if_neg]
    · simp
    · intro h
      apply hk'
      have : k' * (p - 1) = k * (p - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · intro hk
    have : i < k := by simp at hk; omega
    rw [Nat.choose_eq_zero_of_lt this]
    simp

lemma choose_id (i k p : ℕ) (hi : 1 ≤ i) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (i.choose k : ℤ) * ((i + k * (p - 1) : ℕ) : ℤ) =
      (i : ℤ) * (((i - 1).choose k : ℤ) + p * ((i - 1).choose (k - 1) : ℤ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : ((a + 1) * a.choose b : ℕ) = (a + 1).choose (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq a b
  have h2 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) := Nat.choose_succ_succ a b
  have h1' : ((a : ℤ) + 1) * (a.choose b : ℤ) = ((a + 1).choose (b + 1) : ℤ) * ((b : ℤ) + 1) := by
    exact_mod_cast h1
  have h2' : ((a + 1).choose (b + 1) : ℤ) = (a.choose b : ℤ) + (a.choose (b + 1) : ℤ) := by
    exact_mod_cast h2
  push_cast
  linear_combination (q : ℤ) * h1'.symm + ((a : ℤ) + 1) * h2'

lemma map_chernEval (p : ℕ) (Q : MvPolynomial (Fin N) ℤ) :
    map (Int.castRingHom (ZMod p)) (chernEval ℤ N Q) =
      chernEval (ZMod p) N (map (Int.castRingHom (ZMod p)) Q) := by
  have h : (map (Int.castRingHom (ZMod p))).comp (chernEval ℤ N).toRingHom =
      (chernEval (ZMod p) N).toRingHom.comp (map (Int.castRingHom (ZMod p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [chernEval]
    · intro a; simp [chernEval, map_esymm]
  exact congrArg (fun F => F Q) h

lemma map_tp (p : ℕ) (f : MvPolynomial (Fin N) ℤ) :
    map (Int.castRingHom (ZMod p)) (totalPower ℤ p N f) =
      totalPower (ZMod p) p N (map (Int.castRingHom (ZMod p)) f) := by
  have h : (map (Int.castRingHom (ZMod p))).comp (totalPower ℤ p N).toRingHom =
      (totalPower (ZMod p) p N).toRingHom.comp (map (Int.castRingHom (ZMod p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [totalPower]
    · intro a; simp [totalPower]
  exact congrArg (fun F => F f) h

end O270M448747

open O270M448747 in
theorem OMA.solution : type_of% @OMA.S_mo_448747.main := by
  intro p N i k hp hi j hj
  obtain ⟨c, ⟨Q0, hQ0, hc0⟩, hc⟩ := integral p N i k hp hi j hj
  have huniqZ : ∀ Q : MvPolynomial (Fin N) ℤ,
      chernEval ℤ N Q = totalPower ℤ p N (esymm (Fin N) ℤ i) → Q = Q0 :=
    fun Q hQ => chernEval_injective ℤ (hQ.trans hQ0.symm)
  -- the exact integer value of the coefficient
  have hcval : c = (-1) ^ (k * (p - 1)) *
      (if k = 0 then 1 else (((i - 1).choose k : ℤ) + p * ((i - 1).choose (k - 1) : ℤ))) := by
    have hi0 : (i : ℤ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    apply mul_left_cancel₀ hi0
    rw [hc]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, mul_assoc, choose_id i k p hi (by omega) (by omega)]
      ring
  refine ⟨⟨Q0, hQ0, huniqZ⟩, fun Q hQ => ?_, fun hpr => ?_, fun hpr Q hQ => ?_⟩
  · rw [huniqZ Q hQ, hc0, hc]
  · refine ⟨map (Int.castRingHom (ZMod p)) Q0, ?_, fun Q hQ => ?_⟩
    · beta_reduce
      rw [← map_chernEval, hQ0, map_tp, map_esymm]
    · beta_reduce at hQ
      apply chernEval_injective (ZMod p)
      rw [hQ, ← map_chernEval, hQ0, map_tp, map_esymm]
  · have hQ' : Q = map (Int.castRingHom (ZMod p)) Q0 := by
      apply chernEval_injective (ZMod p)
      rw [hQ, ← map_chernEval, hQ0, map_tp, map_esymm]
    haveI := Fact.mk hpr
    have hsign : ((-1 : ZMod p) ^ (k * (p - 1))) = 1 := by
      rw [mul_comm, pow_mul, ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 one_ne_zero), one_pow]
    rw [hQ', coeff_map, hc0, hcval]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk]
      rw [eq_intCast]
      push_cast
      rw [hsign, ZMod.natCast_self]
      ring
