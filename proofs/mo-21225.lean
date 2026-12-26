import OMAStatements.S_mo_21225
import Mathlib

open MvPolynomial OMA.S_mo_21225

namespace OMA_Helpers

abbrev E : Type := Gen →₀ ℕ

abbrev ga : Gen := Sum.inl (Sum.inl 0)
abbrev gu : Gen := Sum.inl (Sum.inl 1)
abbrev gx (i : ℕ) : Gen := Sum.inl (Sum.inr i)
abbrev gt (i : ℕ) : Gen := Sum.inr i

noncomputable def tdeg : E →+ ℕ := Finsupp.weight (Sum.elim (fun _ => 0) fun _ => 1)

noncomputable def t (i : ℕ) : Fin 3 → E :=
  ![Finsupp.single ga 1 + Finsupp.single (gt (i+1)) 1,
    Finsupp.single gu 1 + Finsupp.single (gx i) 1,
    Finsupp.single ga 1 + Finsupp.single (gt 0) 1 + Finsupp.single (gx i) 1]

lemma tdeg_t (i : ℕ) (s : Fin 3) : tdeg (t i s) ≤ 1 := by
  fin_cases s <;> simp [t, tdeg, Finsupp.weight_single]

lemma tdeg_tau (i : ℕ) : tdeg (Finsupp.single (gt i) 2) = 2 := by
  simp [tdeg, Finsupp.weight_single]

lemma split (m : E) (i : ℕ) (h : 2 ≤ m (gt i)) :
    m - Finsupp.single (gt i) 2 + Finsupp.single (gt i) 2 = m :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)

lemma tdeg_lt (m : E) (i : ℕ) (s : Fin 3) :
    tdeg (t i s + m) < tdeg (m + Finsupp.single (gt i) 2) := by
  have := tdeg_t i s
  rw [map_add, map_add, tdeg_tau]; omega

open Classical in
noncomputable def L (g : E → Coef) (m : E) : Coef :=
  if h : ∃ i, 2 ≤ m (gt i) then
    ∑ s : Fin 3, L g (t h.choose s + (m - Finsupp.single (gt h.choose) 2)) else g m
termination_by tdeg m
decreasing_by
  have := tdeg_lt (m - Finsupp.single (gt h.choose) 2) h.choose s
  rwa [split m _ h.choose_spec] at this

lemma ind {P : E → Prop} (h0 : ∀ m : E, (∀ i, m (gt i) < 2) → P m)
    (h1 : ∀ (m : E) (i : ℕ), (∀ s, P (t i s + m)) → P (m + Finsupp.single (gt i) 2)) (m : E) :
    P m := by
  induction hd : tdeg m using Nat.strong_induction_on generalizing m with
  | _ d ih =>
    by_cases h : ∃ i, 2 ≤ m (gt i)
    · obtain ⟨i, hi⟩ := h
      rw [← split m i hi]
      refine h1 _ _ fun s => ih _ ?_ _ rfl
      have := tdeg_lt (m - Finsupp.single (gt i) 2) i s
      rwa [split m _ hi, hd] at this
    · push Not at h
      exact h0 m h

lemma L_zero (g : E → Coef) (m : E) (h : ∀ i, m (gt i) < 2) : L g m = g m := by
  rw [L, dif_neg]
  push Not
  exact h

lemma L_rec (g : E → Coef) (m : E) (i : ℕ) :
    L g (m + Finsupp.single (gt i) 2) = ∑ s, L g (t i s + m) := by
  induction hd : tdeg m using Nat.strong_induction_on generalizing m i with
  | _ d ih =>
    have h : ∃ j, 2 ≤ (m + Finsupp.single (gt i) 2 : E) (gt j) := ⟨i, by simp⟩
    rw [L, dif_pos h]
    have hj := h.choose_spec
    generalize h.choose = j at hj
    by_cases hij : j = i
    · subst hij
      rw [add_tsub_cancel_right]
    · have hm : 2 ≤ m (gt j) := by
        simpa [Finsupp.single_apply, Ne.symm hij] using hj
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single (gt j) 2 := ⟨_, (split m j hm).symm⟩
      have e1 : m' + Finsupp.single (gt j) 2 + Finsupp.single (gt i) 2 - Finsupp.single (gt j) 2
          = m' + Finsupp.single (gt i) 2 := by
        rw [add_right_comm, add_tsub_cancel_right]
      rw [e1]
      have e2 : ∀ s, L g (t j s + (m' + Finsupp.single (gt i) 2))
          = ∑ s', L g (t i s' + (t j s + m')) := fun s => by
        rw [← add_assoc]
        exact ih _ (hd ▸ tdeg_lt m' j s) _ _ rfl
      have e3 : ∀ s, L g (t i s + (m' + Finsupp.single (gt j) 2))
          = ∑ s', L g (t j s' + (t i s + m')) := fun s => by
        rw [← add_assoc]
        refine ih _ ?_ _ _ rfl
        have := tdeg_t i s
        rw [← hd, map_add, map_add, tdeg_tau]; omega
      simp_rw [e2, e3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
      rw [add_left_comm]

noncomputable def al : E →+ (ℕ →₀ ℕ) :=
  Finsupp.weight (Sum.elim (Sum.elim (fun _ => 0) fun i => Finsupp.single i 2)
    fun i => Finsupp.single i 1)

lemma al_apply (m : E) (i : ℕ) : al m i = 2 * m (gx i) + m (gt i) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]; ring
  | single g e =>
    rcases g with (g | j) | j <;>
      simp [al, Finsupp.weight_single, Finsupp.single_apply] <;> split_ifs <;> simp [mul_comm]

lemma mon_add {σ : Type*} (x y : σ →₀ ℕ) : (monomial (x + y) (1 : ZMod 2) : MvPolynomial σ (ZMod 2))
    = monomial x 1 * monomial y 1 := by
  simp [monomial_mul]

lemma forget_mon (m : E) :
    forget (monomial m 1) = 0 ^ m ga * monomial (al m) 1 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mon_add, map_mul, hx, hy, map_add, Finsupp.add_apply, pow_add, mon_add]; ring
  | single g e =>
    rw [← X_pow_eq_monomial, map_pow]
    rcases g with (g | j) | j
    · fin_cases g <;> simp [forget, al, Finsupp.weight_single]
    · simp [forget, al, Finsupp.weight_single, X_pow_eq_monomial, monomial_pow]
    · simp [forget, al, Finsupp.weight_single, X_pow_eq_monomial]

lemma deg_al (m : E) : (deg (al m) : ℤ) =
    (Finsupp.weight degGen m).1 + (Finsupp.weight degGen m).2 + m ga := by
  have hadd : ∀ x y, deg (x + y) = deg x + deg y := fun x y =>
    Finsupp.sum_add_index' (by simp) (by intros; ring)
  have hs : ∀ i e, deg (Finsupp.single i e) = e * (2 ^ (i+1) - 1) := fun i e =>
    Finsupp.sum_single_index (by simp)
  induction m using Finsupp.induction_linear with
  | zero => simp [deg]
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hadd, Nat.cast_add, hx, hy, Prod.fst_add, Prod.snd_add]
    ring
  | single g e =>
    rcases g with (g | j) | j
    · fin_cases g <;> simp [al, Finsupp.weight_single, degGen, degCoef, deg]
    · simp only [al, Finsupp.weight_single, degGen, Sum.elim_inl, Sum.elim_inr,
        Finsupp.smul_single, hs]
      simp
      ring
    · simp only [al, Finsupp.weight_single, degGen, Sum.elim_inl, Sum.elim_inr,
        Finsupp.smul_single, hs]
      simp
      ring

lemma slice_al (m : E) (h : ∀ i, m (gt i) < 2) : (slice (al m) : ℤ) =
    (Finsupp.weight degGen m).2 + m ga + m gu := by
  have h1 : m.support ⊆ ((Finset.univ : Finset (Fin 2)).disjSum (al m).support).disjSum
      (al m).support := by
    intro g hg
    rw [Finsupp.mem_support_iff] at hg
    rcases g with (g | j) | j
    · simp
    · simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finsupp.mem_support_iff, al_apply]
      change m (gx j) ≠ 0 at hg
      omega
    · simp only [Finset.inr_mem_disjSum, Finsupp.mem_support_iff, al_apply]
      change m (gt j) ≠ 0 at hg
      omega
  have h2 : (Finsupp.weight degGen m).2 = m.sum fun g e => (e : ℤ) * (degGen g).2 := by
    rw [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum]
    simp [Finsupp.sum]
  rw [h2, Finsupp.sum_of_support_subset _ h1 _ (by simp), Finset.sum_disjSum, Finset.sum_disjSum,
    slice, Finsupp.sum]
  have h3 : ∀ i, al m i / 2 = m (gx i) := fun i => by
    have := h i; rw [al_apply]; omega
  have h4 : ∀ i, al m i % 2 = m (gt i) := fun i => by
    have := h i; rw [al_apply]; omega
  simp only [h3, h4, Finset.sum_add_distrib]
  simp [degGen, degCoef, Fin.sum_univ_two]
  ring

noncomputable def g0 (f : Classical →ₗ[ZMod 2] ZMod 2) (k : ℤ) (m : E) : Coef :=
  f (monomial (al m) 1) • (X 0 ^ m ga * X 1 ^ (m gu + (k - slice (al m)).toNat))

lemma L_a (f : Classical →ₗ[ZMod 2] ZMod 2) (k : ℤ) (j : Fin 2) (m : E) :
    L (g0 f k) (Finsupp.single (Sum.inl (Sum.inl j)) 1 + m) = X j * L (g0 f k) m := by
  induction m using ind with
  | h0 m h =>
    rw [L_zero _ _ h, L_zero _ _ (by simpa using h)]
    have : al (Finsupp.single (Sum.inl (Sum.inl j)) 1 + m) = al m := by
      simp [al, Finsupp.weight_single]
    simp only [g0, this]
    rw [mul_smul_comm]
    congr 1
    fin_cases j <;> simp [pow_add] <;> ring
  | h1 m i h =>
    rw [← add_assoc, L_rec, L_rec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← h, add_left_comm]

lemma w_t (i : ℕ) (s : Fin 3) :
    Finsupp.weight degGen (t i s) = Finsupp.weight degGen (Finsupp.single (gt i) 2) := by
  fin_cases s <;> simp [t, Finsupp.weight_single, degGen, degCoef] <;> ring_nf <;> simp

lemma L_deg (f : Classical →ₗ[ZMod 2] ZMod 2) (n k : ℤ)
    (hf : ∀ α, f (monomial α 1) ≠ 0 → (deg α : ℤ) = n + k ∧ (slice α : ℤ) ≤ k) (m : E) :
    IsWeightedHomogeneous degCoef (L (g0 f k) m) (Finsupp.weight degGen m - (n, k)) := by
  induction m using ind with
  | h0 m h =>
    rw [L_zero _ _ h, g0]
    by_cases h0 : f (monomial (al m) 1) = 0
    · rw [h0, zero_smul]; exact isWeightedHomogeneous_zero _ _ _
    · obtain ⟨h1, h2⟩ := hf _ h0
      rw [smul_eq_C_mul]
      have := ((isWeightedHomogeneous_C degCoef (f (monomial (al m) 1))).mul
        (((isWeightedHomogeneous_X (ZMod 2) degCoef 0).pow (m ga)).mul
        ((isWeightedHomogeneous_X (ZMod 2) degCoef 1).pow (m gu + (k - slice (al m)).toNat))))
      convert this using 1
      have h3 := deg_al m
      have h4 := slice_al m h
      have h5 : (((k - slice (al m)).toNat : ℕ) : ℤ) = k - slice (al m) := by omega
      ext
      · simp [degCoef]; omega
      · simp [degCoef]; omega
  | h1 m i h =>
    rw [L_rec]
    refine IsWeightedHomogeneous.sum _ _ _ fun s _ => ?_
    have e : Finsupp.weight degGen (m + Finsupp.single (gt i) 2)
        = Finsupp.weight degGen (t i s + m) := by
      rw [map_add, map_add, w_t, add_comm]
    rw [e]
    exact h s

noncomputable def Lin (g : E → Coef) : Poly →ₗ[ZMod 2] Coef :=
  (basisMonomials Gen (ZMod 2)).constr (ZMod 2) (L g)

lemma Lin_mon (g : E → Coef) (m : E) : Lin g (monomial m 1) = L g m := by
  have := (basisMonomials Gen (ZMod 2)).constr_basis (ZMod 2) (L g) m
  rwa [coe_basisMonomials] at this

lemma mon_ext {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] {φ ψ : Poly →ₗ[ZMod 2] M}
    (h : ∀ m, φ (monomial m 1) = ψ (monomial m 1)) : φ = ψ :=
  (basisMonomials Gen (ZMod 2)).ext (by simpa using h)

lemma rel_eq (i : ℕ) : tau i ^ 2 - (a * tau (i + 1) + (u + a * tau 0) * xi i)
    = monomial (Finsupp.single (gt i) 2) 1 - ∑ s, monomial (t i s) (1 : ZMod 2) := by
  simp only [Fin.sum_univ_three, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mon_add, ← X_pow_eq_monomial, pow_one, tau, a, u, xi]
  ring

lemma rel_mul (m : E) (i : ℕ) :
    monomial m 1 * (tau i ^ 2 - (a * tau (i + 1) + (u + a * tau 0) * xi i))
    = monomial (m + Finsupp.single (gt i) 2) 1 - ∑ s, monomial (t i s + m) (1 : ZMod 2) := by
  rw [rel_eq, mul_sub, Finset.mul_sum, mon_add]
  simp only [mon_add, mul_comm]

lemma Lin_rel (g : E → Coef) (p : Poly) (hp : p ∈ relations) : Lin g p = 0 := by
  suffices h : ∀ q, Lin g (q * p) = 0 by simpa using h 1
  unfold relations at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => intro q; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro q
    have : (Lin g).comp (LinearMap.mulRight (ZMod 2)
        (tau i ^ 2 - (a * tau (i + 1) + (u + a * tau 0) * xi i))) = 0 := by
      refine mon_ext fun m => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
      rw [rel_mul, map_sub, map_sum]
      simp only [Lin_mon]
      rw [L_rec, sub_self]
    exact LinearMap.congr_fun this q

lemma forget_rel (i : ℕ) : forget (tau i ^ 2 - (a * tau (i + 1) + (u + a * tau 0) * xi i)) = 0 := by
  simp [forget, tau, a, u, xi]

lemma forget_step (m : E) (i : ℕ) : forget (monomial (m + Finsupp.single (gt i) 2) 1)
    = ∑ s, forget (monomial (t i s + m) 1) := by
  rw [← sub_eq_zero, ← map_sum, ← map_sub, ← rel_mul, map_mul, forget_rel, mul_zero]

lemma L_forget (f : Classical →ₗ[ZMod 2] ZMod 2) (k : ℤ) (m : E) :
    f (forget (monomial m 1)) = forgetCoef (L (g0 f k) m) := by
  induction m using ind with
  | h0 m h =>
    rw [L_zero _ _ h, g0, forget_mon]
    by_cases h0 : m ga = 0
    · simp [h0, forgetCoef]
    · simp [h0, forgetCoef]
  | h1 m i h =>
    rw [L_rec, map_sum, ← Finset.sum_congr rfl fun s _ => h s, ← map_sum, forget_step]

lemma exists_op (n k : ℤ) (f : Classical →ₗ[ZMod 2] ZMod 2)
    (hf : ∀ α, f (monomial α 1) ≠ 0 → (deg α : ℤ) = n + k ∧ (slice α : ℤ) ≤ k) :
    ∃ θ : Operation (n, k), Underlies f θ := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
    (Ideal.Quotient.mkₐ (ZMod 2) relations).toLinearMap
    (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  have key : ∀ p, Lin (g0 f k) (s (Ideal.Quotient.mk relations p)) = Lin (g0 f k) p := by
    intro p
    rw [← sub_eq_zero, ← map_sub]
    refine Lin_rel _ _ (Ideal.Quotient.eq.1 ?_)
    exact LinearMap.congr_fun hs (Ideal.Quotient.mk relations p)
  have lin : ∀ (c : Coef) (p : Poly), Lin (g0 f k) (unit c * p) = c * Lin (g0 f k) p := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C r =>
      intro p
      rw [show unit (C r) = C r from rename_C _ _, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
    | add x y hx hy => intro p; rw [map_add, add_mul, map_add, hx, hy, add_mul]
    | mul_X x j hx =>
      intro p
      rw [map_mul unit, mul_assoc, hx, mul_assoc]
      congr 1
      have : (Lin (g0 f k)).comp (LinearMap.mulLeft (ZMod 2) (unit (X j)))
          = (LinearMap.mulLeft (ZMod 2) (X j)).comp (Lin (g0 f k)) := by
        refine mon_ext fun m => ?_
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Lin_mon]
        rw [← L_a, unit, rename_X, X, monomial_mul, one_mul, Lin_mon]
      exact LinearMap.congr_fun this p
  refine ⟨⟨(Lin (g0 f k)).comp s, ?_, ?_⟩, ?_⟩
  · intro c x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, LinearMap.comp_apply, LinearMap.comp_apply, key, key, lin]
  · intro p W hp
    rw [LinearMap.comp_apply, key, p.as_sum, map_sum]
    refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    have h1 : (monomial m (coeff m p) : Poly) = coeff m p • monomial m 1 := by
      simp [smul_monomial]
    rw [h1, map_smul, Lin_mon, smul_eq_C_mul, ← hp (mem_support_iff.1 hm)]
    simpa using (isWeightedHomogeneous_C degCoef (coeff m p)).mul (L_deg f n k hf m)
  · intro p
    change f (forget p) = forgetCoef (Lin (g0 f k) (s (Ideal.Quotient.mk relations p)))
    rw [key]
    have : f.comp forget.toLinearMap = forgetCoef.toLinearMap.comp (Lin (g0 f k)) := by
      refine mon_ext fun m => ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Lin_mon]
      exact L_forget f k m
    exact LinearMap.congr_fun this p

/-- the standard lift of a classical monomial -/
noncomputable def lft (α : ℕ →₀ ℕ) : E :=
  Finsupp.sumElim (Finsupp.sumElim 0 (α.mapRange (· / 2) rfl)) (α.mapRange (· % 2) rfl)

lemma al_lft (α : ℕ →₀ ℕ) : al (lft α) = α := by
  ext i
  rw [al_apply]
  simp [lft]
  omega

lemma forget_lft (α : ℕ →₀ ℕ) : forget (monomial (lft α) 1) = monomial α 1 := by
  rw [forget_mon, al_lft]; simp [lft]

lemma forget_surj : Function.Surjective forget := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C r => exact ⟨C r, by simp [forget]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; exact ⟨x + y, map_add _ _ _⟩
  | mul_X x i hx =>
    obtain ⟨x, rfl⟩ := hx; exact ⟨x * tau i, by simp [forget, tau]⟩

lemma necessary (n k : ℤ) (f : Classical →ₗ[ZMod 2] ZMod 2) (θ : Operation (n, k))
    (h : Underlies f θ) (α : ℕ →₀ ℕ) (hα : f (monomial α 1) ≠ 0) :
    (deg α : ℤ) = n + k ∧ (slice α : ℤ) ≤ k := by
  rw [← forget_lft, h] at hα
  have hd := θ.degree (monomial (lft α) 1) _ (isWeightedHomogeneous_monomial degGen _ _ rfl)
  generalize θ.toFun (Ideal.Quotient.mk relations (monomial (lft α) 1)) = c at hα hd
  have : ∃ d ∈ c.support, d 0 = 0 := by
    by_contra hc
    push Not at hc
    apply hα
    rw [c.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [forgetCoef, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, hc d hd]
  obtain ⟨d, hd1, hd2⟩ := this
  have h1 := hd (mem_support_iff.1 hd1)
  have h2 := deg_al (lft α)
  have h3 := slice_al (lft α) (fun i => by simp [lft]; omega)
  rw [al_lft] at h2 h3
  have h4 : lft α ga = 0 := by simp [lft]
  have h5 : lft α gu = 0 := by simp [lft]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  have h6 := congrArg Prod.fst h1
  have h7 := congrArg Prod.snd h1
  simp [Fin.sum_univ_two, degCoef, hd2] at h6 h7
  rw [h4] at h2 h3
  rw [h5] at h3
  constructor <;> push_cast at * <;> linarith [(Int.natCast_nonneg (d 1))]

lemma slice_le (α : ℕ →₀ ℕ) : 2 * slice α ≤ deg α := by
  unfold slice deg Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  beta_reduce
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1
  have e1 : 2 ^ (i+1) - 1 = 2 * c + 1 := by rw [pow_succ, hc]; omega
  have e2 : 2 ^ i - 1 = c := by omega
  rw [e1, e2]
  have := Nat.div_add_mod (α i) 2
  nlinarith [Nat.zero_le (α i % 2)]

lemma slice_zero (α : ℕ →₀ ℕ) (h : slice α = 0) : α = 0 ∨ α = Finsupp.single 0 1 := by
  have h1 : ∀ i, α i ≠ 0 → i = 0 ∧ α i = 1 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff.1 h) i (Finsupp.mem_support_iff.2 hi)
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h3 : 2 ^ (i+1) - 1 ≠ 0 := by rw [pow_succ]; omega
    simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, h3, or_false] at this
    have h4 : 2 ^ i - 1 = 0 := by omega
    refine ⟨?_, by omega⟩
    by_contra h5
    have := Nat.one_lt_two_pow h5
    omega
  by_cases h0 : α 0 = 0
  · left; ext i
    by_contra hi
    obtain ⟨rfl, _⟩ := h1 i hi
    exact hi h0
  · right; ext i
    by_cases hi : i = 0
    · subst hi; simpa using (h1 0 h0).2
    · rw [Finsupp.single_eq_of_ne hi]
      by_contra h5
      exact hi (h1 i h5).1

lemma lft_al (m : E) (h : ∀ i, m (gt i) < 2) :
    m = Finsupp.single ga (m ga) + (Finsupp.single gu (m gu) + lft (al m)) := by
  ext g
  rcases g with (g | j) | j
  · fin_cases g <;> simp [lft]
  · have h1 := h j
    have h2 : lft (al m) (gx j) = al m j / 2 := by simp [lft]
    rw [al_apply] at h2
    change m (gx j) = _
    rw [Finsupp.add_apply, Finsupp.add_apply, h2, Finsupp.single_eq_of_ne (by simp),
      Finsupp.single_eq_of_ne (by simp)]
    omega
  · have h1 := h j
    have h2 : lft (al m) (gt j) = al m j % 2 := by simp [lft]
    rw [al_apply] at h2
    change m (gt j) = _
    rw [Finsupp.add_apply, Finsupp.add_apply, h2, Finsupp.single_eq_of_ne (by simp),
      Finsupp.single_eq_of_ne (by simp)]
    omega

lemma exists_under (V : ℤ × ℤ) (θ : Operation V) :
    ∃ ψ : Classical →ₗ[ZMod 2] ZMod 2, Underlies ψ θ := by
  let Φ : Poly →ₗ[ZMod 2] ZMod 2 := forgetCoef.toLinearMap.comp
    (θ.toFun.comp (Ideal.Quotient.mkₐ (ZMod 2) relations).toLinearMap)
  have hΦ : ∀ p, Φ p = forgetCoef (θ.toFun (Ideal.Quotient.mk relations p)) := fun _ => rfl
  have hr : ∀ p ∈ relations, Φ p = 0 := fun p hp => by
    rw [hΦ, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero, map_zero]
  have hu : ∀ c p, Φ (unit c * p) = forgetCoef c * Φ p := fun c p => by
    rw [hΦ, hΦ, map_mul, θ.linear, map_mul]
  let S : Classical →ₗ[ZMod 2] Poly :=
    (basisMonomials ℕ (ZMod 2)).constr (ZMod 2) fun α => monomial (lft α) 1
  have hS : ∀ α, S (monomial α 1) = monomial (lft α) 1 := fun α => by
    have := (basisMonomials ℕ (ZMod 2)).constr_basis (ZMod 2)
      (fun α => (monomial (lft α) 1 : Poly)) α
    rwa [coe_basisMonomials] at this
  have main : (Φ.comp S).comp forget.toLinearMap = Φ := by
    refine mon_ext fun m => ?_
    change Φ (S (forget (monomial m 1))) = Φ (monomial m 1)
    induction m using ind with
    | h0 m h =>
      have e : (monomial m 1 : Poly) = unit (X 0 ^ m ga) * (unit (X 1 ^ m gu) *
          monomial (lft (al m)) 1) := by
        conv_lhs => rw [lft_al m h]
        rw [mon_add, mon_add, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
        simp [unit]
      have e' : Φ (monomial m 1) = 0 ^ m ga * Φ (monomial (lft (al m)) 1) := by
        rw [e, hu, hu]; simp [forgetCoef]
      rw [e', forget_mon]
      by_cases h0 : m ga = 0
      · rw [h0, pow_zero, pow_zero, one_mul, one_mul, hS]
      · rw [zero_pow h0, zero_pow h0, zero_mul, zero_mul, map_zero, map_zero]
    | h1 m i h =>
      rw [forget_step, map_sum, map_sum, Finset.sum_congr rfl fun s _ => h s, ← map_sum,
        eq_comm, ← sub_eq_zero, ← map_sub, ← rel_mul]
      exact hr _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  exact ⟨Φ.comp S, fun p => LinearMap.congr_fun main p⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_21225.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V θ
    obtain ⟨f, hf⟩ := exists_under V θ
    refine ⟨f, hf, fun g hg => LinearMap.ext fun q => ?_⟩
    obtain ⟨p, rfl⟩ := forget_surj q
    rw [hf p, hg p]
  · exact fun n k f => ⟨fun ⟨θ, h⟩ => necessary n k f θ h, exists_op n k f⟩
  · intro N f hf k hk
    refine exists_op _ _ f fun α hα => ?_
    have h1 := hf α hα
    have h2 := slice_le α
    constructor <;> omega
  · intro n θ f h α hα
    obtain ⟨h1, h2⟩ := necessary n 0 f θ h α hα
    rcases slice_zero α (by omega) with rfl | rfl
    · left; simp [deg] at h1; exact ⟨by omega, rfl⟩
    · right; simp [deg] at h1; exact ⟨by omega, rfl⟩
