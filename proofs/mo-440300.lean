import OMAStatements.S_mo_440300

open scoped LinearAlgebra.Projectivization
open Polynomial

namespace OMA.S_mo_440300

theorem coeff_taylor_top (p : ℚ[X]) (n : ℕ) (hp : p.natDegree ≤ n + 1) (r : ℚ) :
    (taylor r p).coeff n = p.coeff n + (n + 1) * p.coeff (n + 1) * r := by
  rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (by simp) (n + 2) (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [eval_monomial, Nat.choose_succ_self_right]
  · intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]; simp

theorem alt_sum {ι : Type} [DecidableEq ι] (d : ι → ℚ) (s : Finset ι) :
    ∀ (p : ℚ[X]), p.natDegree ≤ s.card → ∀ x : ℚ,
      ∑ S ∈ s.powerset, (-1) ^ S.card * p.eval (x - ∑ i ∈ S, d i) =
        s.card.factorial * p.coeff s.card * ∏ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty =>
    intro p hp x
    have := eq_C_of_natDegree_le_zero (by simpa using hp)
    rw [this]; simp
  | insert a s ha ih =>
    intro p hp x
    rw [Finset.card_insert_of_notMem ha] at hp ⊢
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    let q := p - taylor (-d a) p
    have hq : q.natDegree ≤ s.card := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases Nat.lt_or_ge (s.card + 1) N with h | h
      · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), sub_zero]
      · obtain rfl : N = s.card + 1 := by omega
        rw [coeff_sub, coeff_taylor_top p _ (by omega),
          coeff_eq_zero_of_natDegree_lt (n := s.card + 1 + 1) (by omega)]
        simp
    have h1 := ih q hq x
    rw [coeff_sub, coeff_taylor_top p _ hp] at h1
    rw [Finset.prod_insert ha, Nat.factorial_succ]
    push_cast
    rw [show ((s.card : ℚ) + 1) * s.card.factorial * p.coeff (s.card + 1) * (d a * ∏ i ∈ s, d i)
      = s.card.factorial * (p.coeff s.card - (p.coeff s.card +
        (s.card + 1) * p.coeff (s.card + 1) * -d a)) * ∏ i ∈ s, d i by ring, ← h1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    rw [Finset.card_insert_of_notMem haS, Finset.sum_insert haS, eval_sub, taylor_eval, pow_succ]
    rw [show x - ∑ i ∈ S, d i + -d a = x - (d a + ∑ i ∈ S, d i) by ring]
    ring

noncomputable def chiPoly (n : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range n, C (((i : ℚ) + 1)⁻¹) * (X + C ((i : ℚ) + 1))

theorem chiPoly_eval (n : ℕ) (m : ℤ) : (chiPoly n).eval (m : ℚ) = chi n m := by
  unfold chiPoly chi
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_add, eval_X]
  field_simp
  ring

theorem chiPoly_deg (n : ℕ) : (chiPoly n).natDegree ≤ n ∧
    (n.factorial : ℚ) * (chiPoly n).coeff n = 1 := by
  induction n with
  | zero => simp [chiPoly]
  | succ n ih =>
    have e : chiPoly (n + 1) = chiPoly n * (C (((n : ℚ) + 1)⁻¹) * (X + C ((n : ℚ) + 1))) :=
      Finset.prod_range_succ _ _
    have hl : (C (((n : ℚ) + 1)⁻¹) * (X + C ((n : ℚ) + 1))).natDegree ≤ 1 := by
      compute_degree
    constructor
    · rw [e]; exact natDegree_mul_le.trans (Nat.add_le_add ih.1 hl)
    · rw [e, coeff_mul_add_eq_of_natDegree_le ih.1 hl, Nat.factorial_succ]
      have : (C (((n : ℚ) + 1)⁻¹) * (X + C ((n : ℚ) + 1))).coeff 1 = ((n : ℚ) + 1)⁻¹ := by
        rw [coeff_C_mul, coeff_add, coeff_X_one, coeff_C_succ, add_zero, mul_one]
      rw [this]
      push_cast
      have h0 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      linarith [ih.2]

theorem koszul (n : ℕ) (d : Fin n → ℤ) : koszulChi n d = ∏ i, (d i : ℚ) := by
  have h := alt_sum (fun i => (d i : ℚ)) Finset.univ (chiPoly n) (by simpa using (chiPoly_deg n).1) 0
  rw [Finset.card_univ, Fintype.card_fin, (chiPoly_deg n).2, one_mul] at h
  rw [← h, koszulChi, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← chiPoly_eval]
  push_cast
  rw [zero_sub]

/-- The four cubes of the slope of a tangent plane. -/
noncomputable def val : Fin 4 → ℂ := ![81 / 784, 81 / 676, 49 / 784, 49 / 676]

/-- The member of the pencil with slope u. -/
noncomputable def pl (u : ℂ) : Fin 4 → ℂ := ![1, 4, u, 9 * u]

theorem pl_ne (u : ℂ) : pl u ≠ 0 := fun h => by simpa [pl] using congrFun h 0

theorem contains_iff (a : Fin 4 → ℂ) : ContainsLine a ↔ a 1 = 4 * a 0 ∧ a 3 = 9 * a 2 := by
  unfold ContainsLine
  constructor
  · intro h
    have h1 := h ![4, -1, 0, 0] (by simp) (by simp)
    have h2 := h ![0, 0, 9, -1] (by simp) (by simp)
    simp [Fin.sum_univ_four] at h1 h2
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩ p hp hq
    rw [Fin.sum_univ_four, h1, h2]
    linear_combination a 0 * hp + a 2 * hq

theorem contains_smul {a : Fin 4 → ℂ} (h : ContainsLine a) (c : ℂ) : ContainsLine (c • a) := by
  rw [contains_iff] at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul, h.1, h.2]
  exact ⟨by ring, by ring⟩

theorem tangent_smul {a : Fin 4 → ℂ} (h : TangentToFermat a) (c : ℂ) : TangentToFermat (c • a) := by
  obtain ⟨p, h0, h1, k, h2⟩ := h
  exact ⟨p, h0, h1, c * k, fun i => by simp only [Pi.smul_apply, smul_eq_mul, h2]; ring⟩

theorem mem_mk (a : Fin 4 → ℂ) (ha : a ≠ 0) :
    Projectivization.mk ℂ a ha ∈ tangentPlanes ↔ ContainsLine a ∧ TangentToFermat a := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ a ha
  change ContainsLine _ ∧ TangentToFermat _ ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← hc] at h1 h2
    have e : a = (c⁻¹ : ℂˣ).val • (c • a) := by
      rw [Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    rw [e]
    exact ⟨contains_smul h1 _, tangent_smul h2 _⟩
  · rintro ⟨h1, h2⟩
    rw [← hc]
    exact ⟨contains_smul h1 _, tangent_smul h2 _⟩

theorem tangent_pl (u : ℂ) : TangentToFermat (pl u) ↔ ∃ i, u ^ 3 = val i := by
  constructor
  · rintro ⟨p, h0, h1, c, h2⟩
    have e0 := h2 0
    have e1 := h2 1
    have e2 := h2 2
    have e3 := h2 3
    simp only [pl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
    have hc : c ≠ 0 := by rintro rfl; simp at e0
    have f1 : (p 1 - 2 * p 0) * (p 1 + 2 * p 0) = 0 := by
      have : 3 * c * ((p 1 - 2 * p 0) * (p 1 + 2 * p 0)) = 0 := by linear_combination 4 * e0 - e1
      simpa [hc] using this
    have f3 : (p 3 - 3 * p 2) * (p 3 + 3 * p 2) = 0 := by
      have : 3 * c * ((p 3 - 3 * p 2) * (p 3 + 3 * p 2)) = 0 := by linear_combination 9 * e2 - e3
      simpa [hc] using this
    rw [Fin.sum_univ_four] at h1
    have hp0 : p 0 ≠ 0 := by intro h; rw [h] at e0; simp at e0
    have key : ∀ A B : ℂ, B ≠ 0 → p 0 ^ 3 * A + p 2 ^ 3 * B = 0 → u ^ 3 = A ^ 2 / B ^ 2 := by
      intro A B hB h
      have hu : u * p 0 ^ 2 = p 2 ^ 2 := by
        have : 3 * c * (u * p 0 ^ 2 - p 2 ^ 2) = 0 := by linear_combination e2 - u * e0
        have h3 : (3 * c : ℂ) ≠ 0 := by simp [hc]
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h3)
      rw [eq_div_iff (pow_ne_zero _ hB)]
      have h6 : p 0 ^ 6 ≠ 0 := pow_ne_zero _ hp0
      apply mul_right_cancel₀ h6
      have : u ^ 3 * p 0 ^ 6 = p 2 ^ 6 := by
        calc u ^ 3 * p 0 ^ 6 = (u * p 0 ^ 2) ^ 3 := by ring
          _ = _ := by rw [hu]; ring
      linear_combination B ^ 2 * this + (p 2 ^ 3 * B - p 0 ^ 3 * A) * h
    rcases mul_eq_zero.1 f1 with g1 | g1 <;> rcases mul_eq_zero.1 f3 with g3 | g3
    · refine ⟨0, ?_⟩
      have a1 : p 1 = 2 * p 0 := by linear_combination g1
      have a3 : p 3 = 3 * p 2 := by linear_combination g3
      rw [a1, a3] at h1
      rw [key 9 28 (by norm_num) (by linear_combination h1)]; norm_num [val]
    · refine ⟨1, ?_⟩
      have a1 : p 1 = 2 * p 0 := by linear_combination g1
      have a3 : p 3 = -3 * p 2 := by linear_combination g3
      rw [a1, a3] at h1
      rw [key 9 (-26) (by norm_num) (by linear_combination h1)]; norm_num [val]
    · refine ⟨2, ?_⟩
      have a1 : p 1 = -2 * p 0 := by linear_combination g1
      have a3 : p 3 = 3 * p 2 := by linear_combination g3
      rw [a1, a3] at h1
      rw [key (-7) 28 (by norm_num) (by linear_combination h1)]; change _ = (49 / 784 : ℂ); norm_num
    · refine ⟨3, ?_⟩
      have a1 : p 1 = -2 * p 0 := by linear_combination g1
      have a3 : p 3 = -3 * p 2 := by linear_combination g3
      rw [a1, a3] at h1
      rw [key (-7) (-26) (by norm_num) (by linear_combination h1)]; change _ = (49 / 676 : ℂ); norm_num
  · rintro ⟨i, hi⟩
    have build : ∀ A B e f : ℂ, A ≠ 0 → B ≠ 0 → e ^ 2 = 4 → f ^ 2 = 9 → 1 + e ^ 3 = A →
        1 + f ^ 3 = B → u ^ 3 = A ^ 2 / B ^ 2 → TangentToFermat (pl u) := by
      intro A B e f hA hB he hf hA' hB' h
      have hu : u ≠ 0 := by
        rintro rfl
        have : A ^ 2 / B ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
        exact this (by rw [← h]; norm_num)
      have h' : u ^ 3 * B ^ 2 = A ^ 2 := by rw [h]; field_simp
      -- p2 / p0 = -A / (B u)
      let t : ℂ := -A / (B * u)
      have ht : t * (B * u) = -A := by simp only [t]; field_simp
      have ht2 : t ^ 2 = u := by
        have h3 : (B * u) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hB hu)
        apply mul_right_cancel₀ h3
        linear_combination (t * (B * u) - A) * ht - h'
      have ht3 : t ^ 3 * B = -A := by
        linear_combination t * B * ht2 + ht
      refine ⟨![1, e, t, f * t], fun h => by simpa using congrFun h 0, ?_, 1 / 3, ?_⟩
      · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hA' + t ^ 3 * hB' + ht3
      · intro i
        fin_cases i
        · simp [pl]
        · simp [pl]; linear_combination -he
        · simp [pl]; linear_combination -ht2
        · simp [pl]; linear_combination -9 * ht2 - t ^ 2 * hf
    fin_cases i
    · exact build 9 28 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hi]; norm_num [val])
    · exact build 9 (-26) 2 (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [hi]; norm_num [val])
    · exact build (-7) 28 (-2) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [hi]; norm_num [val])
    · exact build (-7) (-26) (-2) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [hi]; norm_num [val])

theorem val_inj : Function.Injective val := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [val] at h)

theorem val_ne (i : Fin 4) : val i ≠ 0 := by
  fin_cases i <;> norm_num [val]

theorem count : tangentPlanes.ncard = 12 := by
  have hr : ∀ i, ∃ r : ℂ, r ^ 3 = val i := fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  have hw := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set w := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hwdef
  let g : Fin 4 × Fin 3 → ℙ ℂ (Fin 4 → ℂ) := fun x =>
    Projectivization.mk ℂ (pl (r x.1 * w ^ (x.2 : ℕ))) (pl_ne _)
  have hcube : ∀ x : Fin 4 × Fin 3, (r x.1 * w ^ (x.2 : ℕ)) ^ 3 = val x.1 := by
    intro x
    rw [mul_pow, hr, ← pow_mul, mul_comm (x.2 : ℕ) 3, pow_mul, hw.pow_eq_one, one_pow, mul_one]
  have hg : Function.Injective g := by
    intro x y h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp only [pl, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val, mul_one] at h0 h2
    rw [h0, one_mul] at h2
    have h1 : x.1 = y.1 := val_inj (by rw [← hcube x, ← hcube y, h2])
    have hrn : r x.1 ≠ 0 := fun e => val_ne x.1 (by rw [← hr, e]; norm_num)
    rw [← h1] at h2
    have h3 := hw.pow_inj y.2.2 x.2.2 (mul_left_cancel₀ hrn h2)
    exact Prod.ext h1 (Fin.ext h3.symm)
  have hrange : tangentPlanes = Set.range g := by
    ext H
    constructor
    · intro hH
      have ha : ContainsLine H.rep ∧ TangentToFermat H.rep := hH
      obtain ⟨h1, h2⟩ := (contains_iff _).1 ha.1
      have hne : H.rep 0 ≠ 0 := by
        intro h0
        obtain ⟨p, hp, hs, c, hc⟩ := ha.2
        have hcn : c ≠ 0 := by
          rintro rfl
          exact H.rep_nonzero (funext fun i => by simp [hc i])
        have k : ∀ i, H.rep i = 0 → p i = 0 := by
          intro i hi
          have := hc i
          rw [hi] at this
          simpa [hcn] using this
        have p0 := k 0 h0
        have p1 := k 1 (by rw [h1, h0]; ring)
        rw [Fin.sum_univ_four, p0, p1] at hs
        have hsq : (p 3 - 3 * p 2) * (p 3 + 3 * p 2) = 0 := by
          have : 3 * c * ((p 3 - 3 * p 2) * (p 3 + 3 * p 2)) = 0 := by
            linear_combination h2 - hc 3 + 9 * hc 2
          simpa [hcn] using this
        have p2 : p 2 = 0 := by
          rcases mul_eq_zero.1 hsq with g | g
          · have a3 : p 3 = 3 * p 2 := by linear_combination g
            rw [a3] at hs
            have : (28 : ℂ) * p 2 ^ 3 = 0 := by linear_combination hs
            simpa using this
          · have a3 : p 3 = -3 * p 2 := by linear_combination g
            rw [a3] at hs
            have : (-26 : ℂ) * p 2 ^ 3 = 0 := by linear_combination hs
            simpa using this
        have p3 : p 3 = 0 := by
          rw [p2] at hsq; simpa using hsq
        exact hp (funext fun i => by fin_cases i <;> simp [p0, p1, p2, p3])
      let u := H.rep 2 / H.rep 0
      have hpl : H.rep = H.rep 0 • pl u := by
        funext i
        fin_cases i
        · simp [pl]
        · simp [pl, h1]; ring
        · simp only [pl, u, Pi.smul_apply, smul_eq_mul]; simp; field_simp
        · simp only [pl, u, Pi.smul_apply, smul_eq_mul]; simp [h2]; field_simp
      have hH2 : H = Projectivization.mk ℂ (pl u) (pl_ne u) := by
        conv_lhs => rw [← H.mk_rep]
        rw [Projectivization.mk_eq_mk_iff' ℂ]
        exact ⟨H.rep 0, hpl.symm⟩
      rw [hH2, mem_mk] at hH
      obtain ⟨i, hi⟩ := (tangent_pl u).1 hH.2
      have hrn : r i ≠ 0 := fun e => val_ne i (by rw [← hr, e]; norm_num)
      have : (u / r i) ^ 3 = 1 := by rw [div_pow, hi, hr, div_self (val_ne i)]
      obtain ⟨j, hj, hj2⟩ := hw.eq_pow_of_pow_eq_one this
      refine ⟨(i, ⟨j, hj⟩), ?_⟩
      have : r i * w ^ j = u := by rw [hj2]; field_simp
      rw [hH2]
      simp only [g, this]
    · rintro ⟨x, rfl⟩
      rw [mem_mk]
      exact ⟨(contains_iff _).2 (by simp [pl]), (tangent_pl _).2 ⟨x.1, hcube x⟩⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  simp
end OMA.S_mo_440300

open OMA.S_mo_440300 in
theorem OMA.solution : type_of% @OMA.S_mo_440300.main := by
  refine ⟨koszul, ?_, count⟩
  rw [koszul, count]
  rw [Fin.prod_univ_three]
  change ((12 : ℕ) : ℚ) = ((3 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) * ((2 : ℤ) : ℚ)
  norm_num
