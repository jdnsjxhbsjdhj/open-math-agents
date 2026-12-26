import OMAStatements.S_mo_91747

open OMA.S_mo_91747 Polynomial

lemma dEta_monomial (n : ℕ) (a : E) : dEta (monomial n a) = monomial n (derivative a) := by
  unfold dEta
  rw [lsum_apply, sum_monomial_index]
  · rfl
  · simp

lemma dEta_coeff (g : Polynomial E) (n : ℕ) : (dEta g).coeff n = derivative (g.coeff n) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial m a =>
    rw [dEta_monomial, coeff_monomial, coeff_monomial]
    split <;> simp

lemma ry0_zero : ry0 0 = 0 := by simp [ry0]

lemma ry0_add (g h) : ry0 (g + h) = ry0 g + ry0 h := by
  simp only [ry0, map_add, mul_add]; abel

lemma Ry_coeff (f : D) (n : ℕ) : (Ry f).coeff n = ry0 (f.coeff n) := by
  unfold Ry
  rw [Polynomial.sum_def, finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm; rw [coeff_monomial, if_neg hm]
  · intro hn; rw [notMem_support_iff.mp hn]; simp [ry0_zero]

lemma ry0_inj (g : Polynomial E) (h : ry0 g = 0) : g = 0 := by
  by_contra hg
  have := congrArg (fun p => p.coeff (g.natDegree + 1)) h
  simp only [ry0, coeff_add, coeff_X_mul, dEta_coeff, coeff_zero] at this
  rw [coeff_eq_zero_of_natDegree_lt (p := g) (Nat.lt_succ_self _), map_zero, add_zero] at this
  exact hg (leadingCoeff_eq_zero.mp this)

noncomputable abbrev q0 (g : Polynomial E) : E := g.sum fun b c => ((-(derivative : E →ₗ[B] E)) ^ b) c

noncomputable def qHom : Polynomial E →ₗ[B] E :=
  lsum fun b => (-(derivative : E →ₗ[B] E)) ^ b

lemma qHom_apply (g) : qHom g = q0 g := by
  simp [qHom, q0, lsum_apply]

lemma qHom_monomial (n : ℕ) (a : E) : qHom (monomial n a) = ((-(derivative : E →ₗ[B] E)) ^ n) a := by
  rw [qHom_apply]; unfold q0
  rw [sum_monomial_index]
  simp

lemma ry0_monomial (n : ℕ) (a : E) : ry0 (monomial n a) = monomial (n + 1) a + monomial n (derivative a) := by
  rw [ry0, dEta_monomial, X_mul_monomial]

lemma qHom_ry0 (g : Polynomial E) : qHom (ry0 g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [ry0_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [ry0_monomial, map_add, qHom_monomial, qHom_monomial, pow_succ, Module.End.mul_apply,
      ← map_add, LinearMap.neg_apply, neg_add_cancel, map_zero]

lemma reduce (g : Polynomial E) : ∃ h : Polynomial E, g - C (qHom g) = ry0 h := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    rw [ry0_add, ← ha, ← hb, map_add, map_add]; ring
  | monomial n a =>
    induction n generalizing a with
    | zero =>
      refine ⟨0, ?_⟩
      rw [ry0_zero, qHom_monomial, pow_zero, Module.End.one_apply, monomial_zero_left]
      exact sub_self _
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih (-derivative a)
      refine ⟨monomial n a + h, ?_⟩
      rw [ry0_add, ← hh, ry0_monomial, qHom_monomial, qHom_monomial, pow_succ, Module.End.mul_apply,
        LinearMap.neg_apply, map_neg (monomial n)]
      abel

theorem OMA.solution : type_of% @OMA.S_mo_91747.main := by
  have hcomm : ∀ f : D, Ry (Rx f) = Rx (Ry f) := by
    intro f
    ext1 n
    rw [Ry_coeff]
    cases n with
    | zero => simp [Rx, ry0_zero]
    | succ n => simp only [Rx, coeff_X_mul, Ry_coeff]
  have hadd : ∀ f g : D, Ry (f + g) = Ry f + Ry g := by
    intro f g
    ext1 n
    simp only [coeff_add, Ry_coeff, ry0_add]
  have hC : ∀ (c : Polynomial E), (∀ g, ry0 (c * g) = c * ry0 g) → ∀ f : D, Ry (C c * f) = C c * Ry f := by
    intro c hc f
    ext1 n
    simp only [Ry_coeff, coeff_C_mul, hc]
  have hdX : ∀ g : Polynomial E, dEta (X * g) = X * dEta g := by
    intro g
    ext1 n
    cases n with
    | zero => simp [dEta_coeff]
    | succ n => simp only [dEta_coeff, coeff_X_mul]
  refine ⟨?_, hcomm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    ext1 n
    rw [coeff_sub, Ry_coeff]
    simp only [Reta, coeff_C_mul, Ry_coeff]
    have : dEta (C X * f.coeff n) = f.coeff n + C X * dEta (f.coeff n) := by
      ext1 m
      simp only [dEta_coeff, coeff_C_mul, coeff_add, derivative_mul, derivative_X, one_mul]
    simp only [ry0, this]; ring
  · refine hC _ fun g => ?_
    simp only [ry0, hdX]; ring
  · refine hC _ fun g => ?_
    have : dEta (C (C X) * g) = C (C X) * dEta g := by
      ext1 m
      simp only [dEta_coeff, coeff_C_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [ry0, this]; ring
  · intro P P' h
    have h1 := congrArg Prod.fst h
    exact mul_left_cancel₀ (X_ne_zero) h1
  · intro A K
    constructor
    · intro h
      have h0 := congrArg (fun p => p.coeff 0) h
      simp only [coeff_add, Ry_coeff, Rx, coeff_X_mul_zero, add_zero, coeff_zero] at h0
      have hA : A = Rx A.divX := by
        conv_lhs => rw [← X_mul_divX_add A, ry0_inj _ h0, map_zero, add_zero]
        rfl
      refine ⟨A.divX, hA, ?_⟩
      rw [hA, hcomm] at h
      unfold Rx at h
      rw [← mul_add] at h
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left X_ne_zero)
    · rintro ⟨P, rfl, rfl⟩
      rw [hcomm]
      unfold Rx
      ring
  · intro f
    have hQ : Q f = qHom (f.coeff 0) := (qHom_apply _).symm
    constructor
    · intro h
      obtain ⟨g, hg⟩ := reduce (f.coeff 0)
      rw [← hQ, h, map_zero, sub_zero] at hg
      refine ⟨C g, f.divX, ?_⟩
      have : Ry (C g) = C (f.coeff 0) := by
        ext1 n
        rw [Ry_coeff, coeff_C, coeff_C]
        split
        · exact hg.symm
        · exact ry0_zero
      rw [this, Rx, add_comm, X_mul_divX_add]
    · rintro ⟨A, K, rfl⟩
      change q0 ((Ry A + Rx K).coeff 0) = 0
      rw [← qHom_apply, coeff_add, Ry_coeff]
      simp only [Rx, coeff_X_mul_zero, add_zero, qHom_ry0]
  · intro e
    refine ⟨C (C e), ?_⟩
    change q0 ((C (C e) : D).coeff 0) = e
    rw [← qHom_apply, coeff_C_zero, ← monomial_zero_left, qHom_monomial, pow_zero, Module.End.one_apply]
