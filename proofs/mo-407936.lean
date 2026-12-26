import OMAStatements.S_mo_407936
import Mathlib

open OMA.S_mo_407936

namespace OMA.P407936

open Polynomial

section Poly

variable {A : Type} [CommRing A]

lemma delta (g : A[X]) (m : ℕ) (hg : g.natDegree ≤ m + 1) :
    (g.comp (X + 1) - g).natDegree ≤ m ∧
      (g.comp (X + 1) - g).coeff m = ((m : A) + 1) * g.coeff (m + 1) := by
  have h1 : g.comp (X + 1) = taylor 1 g := by rw [taylor_apply, C_1]
  rw [h1]
  have hc : ∀ j, (taylor 1 g).coeff j = ∑ i ∈ Finset.range (m + 2), ((i + j).choose j : A) * g.coeff (i + j) := by
    intro j
    rw [taylor_coeff, eval_eq_sum_range' (n := m + 2)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hasseDeriv_coeff]; simp
    · exact lt_of_le_of_lt (natDegree_hasseDeriv_le g j) (by omega)
  have hz : ∀ i, m + 1 < i → g.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hi)
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sub, hc, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [hz (i + j) (by omega), mul_zero]
    · simp
  · rw [coeff_sub, hc, Finset.sum_range_succ', Finset.sum_eq_single 0]
    · simp [add_comm 1 m]
    · intro i _ hi1
      rw [hz (i + 1 + m) (by omega), mul_zero]
    · intro h
      exact (h (by simp)).elim

lemma comp_coeff [Nontrivial A] (f : A[X]) (m : ℕ) (hf : f.natDegree ≤ m) :
    (f.comp (X + X ^ 2)).coeff (2 * m) = f.coeff m := by
  have hd : (X + X ^ 2 : A[X]).natDegree = 2 := by compute_degree!
  have hl : (X + X ^ 2 : A[X]).leadingCoeff = 1 := by
    rw [leadingCoeff, hd]; simp [coeff_X]
  rcases hf.lt_or_eq with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt]
    calc (f.comp (X + X ^ 2)).natDegree ≤ f.natDegree * (X + X ^ 2 : A[X]).natDegree := natDegree_comp_le
      _ < 2 * m := by rw [hd]; omega
  · have := coeff_comp_degree_mul_degree (p := f) (q := X + X ^ 2) (by rw [hd]; norm_num)
    rw [hd, h, hl, one_pow, mul_one, mul_comm m 2] at this
    rw [this, leadingCoeff, h]

/-- the residue computation behind the Riemann-Roch formula -/
lemma key [Nontrivial A] (h2 : (2 : A) = 0) (p : A[X]) (m : ℕ) (hp : p.Monic) (hd : p.natDegree = m + 1)
    (hu : IsCoprime p (p.comp (X + 1))) (f r : A[X]) (hf : f.natDegree ≤ m) (hr : r.natDegree ≤ m)
    (h : p ∣ r * p.comp (X + 1) - f.comp (X + X ^ 2)) : r.coeff m = f.coeff m := by
  have h2' : (2 : A[X]) = 0 := by
    have := congrArg (C : A → A[X]) h2
    rwa [C_0, show (2 : A) = ((2 : ℕ) : A) by norm_num, C_eq_natCast, Nat.cast_ofNat] at this
  have hX : (X + 1 : A[X]).comp (X + 1) = X := by
    simp only [add_comp, X_comp, one_comp]; linear_combination h2'
  have hX2 : (X + X ^ 2 : A[X]).comp (X + 1) = X + X ^ 2 := by
    simp only [add_comp, X_comp, pow_comp]; linear_combination (X + 1) * h2'
  have d1 : p ∣ r * p.comp (X + 1) + r.comp (X + 1) * p - f.comp (X + X ^ 2) := by
    have := dvd_add h (Dvd.intro_left (r.comp (X + 1)) rfl : p ∣ r.comp (X + 1) * p)
    convert this using 1; ring
  have d2 : p.comp (X + 1) ∣ r * p.comp (X + 1) + r.comp (X + 1) * p - f.comp (X + X ^ 2) := by
    obtain ⟨q, hq⟩ := h
    have hq' := congrArg (fun g : A[X] => g.comp (X + 1)) hq
    simp only [sub_comp, mul_comp, comp_assoc, hX, hX2, comp_X] at hq'
    refine ⟨r + q.comp (X + 1), ?_⟩
    linear_combination hq'
  have d3 := hu.mul_dvd d1 d2
  have hp1 : (p.comp (X + 1)).Monic := by
    have := hp.comp_X_add_C (1 : A); rwa [C_1] at this
  have hn1 : (p.comp (X + 1)).natDegree = m + 1 := by
    have := natDegree_comp_le (p := p) (q := X + 1)
    have h3 : p.comp (X + 1) = taylor 1 p := by rw [taylor_apply, C_1]
    rw [h3, natDegree_taylor, hd]
  have hr1 : (r.comp (X + 1)).natDegree ≤ m := by
    have h3 : r.comp (X + 1) = taylor 1 r := by rw [taylor_apply, C_1]
    rw [h3, natDegree_taylor]; exact hr
  have hD : r * p.comp (X + 1) + r.comp (X + 1) * p - f.comp (X + X ^ 2) = 0 := by
    by_contra hne
    have := (hp.mul hp1).not_dvd_of_natDegree_lt hne ?_
    · exact this d3
    rw [hp.natDegree_mul hp1, hd, hn1]
    have hdX : (X + X ^ 2 : A[X]).natDegree = 2 := by compute_degree!
    have e1 : (r * p.comp (X + 1)).natDegree ≤ m + (m + 1) := natDegree_mul_le_of_le hr hn1.le
    have e2 : (r.comp (X + 1) * p).natDegree ≤ m + (m + 1) := natDegree_mul_le_of_le hr1 hd.le
    have e3 : (f.comp (X + X ^ 2)).natDegree ≤ m + (m + 1) := by
      refine natDegree_comp_le.trans ?_
      rw [hdX]; omega
    have := natDegree_sub_le_of_le (natDegree_add_le_of_degree_le e1 e2) e3
    omega
  have hE : r * (p.comp (X + 1) - p) + (r.comp (X + 1) - r) * p = f.comp (X + X ^ 2) := by
    linear_combination hD - r * p * h2'
  rw [← comp_coeff f m hf, ← hE, coeff_add]
  obtain ⟨a1, a2⟩ := delta p m hd.le
  have b1 : (r * (p.comp (X + 1) - p)).coeff (2 * m) = r.coeff m * ((m : A) + 1) := by
    rw [two_mul, coeff_mul_add_eq_of_natDegree_le hr a1, a2]
    have : p.coeff (m + 1) = 1 := by rw [← hd]; exact hp.coeff_natDegree
    rw [this, mul_one]
  have b2 : ((r.comp (X + 1) - r) * p).coeff (2 * m) = (m : A) * r.coeff m := by
    rcases m with _ | m
    · have : r.comp (X + 1) - r = 0 := by
        rw [eq_C_of_natDegree_le_zero hr]; simp
      rw [this]; simp
    · obtain ⟨c1, c2⟩ := delta r m hr
      rw [show 2 * (m + 1) = m + (m + 1 + 1) by ring, coeff_mul_add_eq_of_natDegree_le c1 hd.le, c2]
      have : p.coeff (m + 1 + 1) = 1 := by rw [← hd]; exact hp.coeff_natDegree
      rw [this]; push_cast; ring
  rw [b1, b2]
  linear_combination (-(m : A) * r.coeff m) * h2

end Poly

section Base

variable {A : Type} [CommRing A] [Algebra (ZMod 2) A] {𝒜 : ℕ → Submodule (ZMod 2) A}
  [GradedAlgebra 𝒜] {n : ℕ}

lemma two_zero (A : Type) [CommRing A] [Algebra (ZMod 2) A] : (2 : A) = 0 := by
  have : algebraMap (ZMod 2) A 2 = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rw [← this, show (2 : ZMod 2) = ((2 : ℕ) : ZMod 2) by norm_num, map_natCast, Nat.cast_ofNat]

lemma nilp (B : ManifoldCohomology A 𝒜 n) {i : ℕ} (hi : 0 < i) {x : A} (hx : x ∈ 𝒜 i) :
    IsNilpotent x := by
  refine ⟨n + 1, ?_⟩
  have h := SetLike.pow_mem_graded (n + 1) hx
  rw [B.above ((n + 1) • i) (by simp only [smul_eq_mul]; nlinarith)] at h
  simpa using h

lemma sq_injective (B : ManifoldCohomology A 𝒜 n) : Function.Injective B.Sq := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let F : ℕ → Submodule (ZMod 2) A := fun m => ⨆ j : ℕ, ⨆ _ : m ≤ j, 𝒜 j
  have hF : ∀ m, ∀ y ∈ F m, B.Sq y - y ∈ F (m + 1) := by
    intro m y hy
    induction hy using Submodule.iSup_induction' with
    | mem j y hy =>
      by_cases hj : m ≤ j
      · simp only [hj, iSup_pos] at hy
        refine (iSup_mono fun l => iSup_mono' fun hl => ⟨?_, le_rfl⟩ : _ ≤ F (m + 1)) (B.Sq_leading j y hy)
        omega
      · simp only [hj, iSup_false, Submodule.mem_bot] at hy
        subst hy; simp
    | zero => simp
    | add y z _ _ hy hz =>
      have := add_mem hy hz
      convert this using 1
      rw [map_add]; ring
  have hx' : ∀ m, x ∈ F m := by
    intro m
    induction m with
    | zero =>
      have : F 0 = ⊤ := by
        simp only [F, Nat.zero_le, iSup_pos]
        exact (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
      rw [this]; trivial
    | succ m ih =>
      have := hF m x ih
      rw [hx, zero_sub, neg_mem_iff] at this
      exact this
  have h0 : F (n + 1) = ⊥ := by
    simp only [F, iSup_eq_bot]
    exact fun j hj => B.above j hj
  have := hx' (n + 1)
  rw [h0] at this
  exact this

lemma wu_exists [Module.Finite (ZMod 2) A] (B : ManifoldCohomology A 𝒜 n) :
    ∃ v, IsWuClass B.Sq B.μ v := by
  let T : A →ₗ[ZMod 2] Module.Dual (ZMod 2) A := (LinearMap.mul (ZMod 2) A).compr₂ B.μ
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact B.duality a fun b => congrArg (fun φ : Module.Dual (ZMod 2) A => φ b) ha
  have hT' : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hT
  let S : A →ₗ[ZMod 2] A := B.Sq.toAddMonoidHom.toZModLinearMap 2
  obtain ⟨v, hv⟩ := hT' (B.μ ∘ₗ S)
  exact ⟨v, fun x => (congrArg (fun φ : Module.Dual (ZMod 2) A => φ x) hv).symm⟩

end Base

section Bundle

variable {A : Type} [CommRing A] [Algebra (ZMod 2) A] {𝒜 : ℕ → Submodule (ZMod 2) A}
  [GradedAlgebra 𝒜] {n : ℕ}

lemma root_nilp (B : ManifoldCohomology A 𝒜 n) {k : ℕ} {p : A[X]} (hk : 0 < k)
    (hp : IsSWPolynomial 𝒜 B.Sq k p) :
    IsNilpotent (AdjoinRoot.root p) ∧ IsUnit (fiberClass p) := by
  have hc : ∀ i ∈ Finset.range k, AdjoinRoot.of p (p.coeff i) ∈ nilradical (AdjoinRoot p) := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    have := hp.degree_coeff (k - i) (by omega)
    rw [show k - (k - i) = i by omega] at this
    exact mem_nilradical.mpr ((nilp B (by omega) this).map (AdjoinRoot.of p))
  have hs : ∀ y : AdjoinRoot p, ∑ i ∈ Finset.range k, AdjoinRoot.of p (p.coeff i) * y ^ i ∈
      nilradical (AdjoinRoot p) := fun y =>
    Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hc i hi)
  have hev : ∀ y : AdjoinRoot p, eval₂ (AdjoinRoot.of p) y p =
      y ^ k + ∑ i ∈ Finset.range k, AdjoinRoot.of p (p.coeff i) * y ^ i := by
    intro y
    have h := congrArg (eval₂ (AdjoinRoot.of p) y) hp.monic.as_sum
    rw [hp.natDegree] at h
    rw [h]
    simp [eval₂_finset_sum]
  have h1 : IsNilpotent (AdjoinRoot.root p) := by
    have := hev (AdjoinRoot.root p)
    rw [AdjoinRoot.eval₂_root] at this
    have h2 : AdjoinRoot.root p ^ k ∈ nilradical (AdjoinRoot p) := by
      rw [eq_neg_of_add_eq_zero_left this.symm]
      exact neg_mem (hs _)
    exact (IsNilpotent.pow_iff_pos hk.ne').mp (mem_nilradical.mp h2)
  refine ⟨h1, ?_⟩
  have h2 : fiberClass p = eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p + 1) p := by
    rw [fiberClass, ← AdjoinRoot.aeval_eq, aeval_comp, aeval_def]
    simp [AdjoinRoot.algebraMap_eq]
  rw [h2, hev]
  exact (mem_nilradical.mp (hs _)).isUnit_add_left_of_commute (h1.isUnit_add_one.pow k) (Commute.all _ _)

/-- integration along the fiber -/
noncomputable def integral (p : A[X]) (hp : p.Monic) (k : ℕ) : AdjoinRoot p →ₗ[A] A :=
  (lcoeff A (k - 1)).comp (AdjoinRoot.modByMonicHom hp)

lemma integral_mk {p : A[X]} (hp : p.Monic) (k : ℕ) (g : A[X]) :
    integral p hp k (AdjoinRoot.mk p g) = (g %ₘ p).coeff (k - 1) := rfl

lemma rep {p : A[X]} (hp : p.Monic) {m : ℕ} (hd : p.natDegree = m + 1) (y : AdjoinRoot p) :
    ∃ g : A[X], g.natDegree ≤ m ∧ y = AdjoinRoot.mk p g ∧ integral p hp (m + 1) y = g.coeff m := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨g, by rw [Subsingleton.elim g 0]; simp, rfl, Subsingleton.elim _ _⟩
  refine ⟨g %ₘ p, ?_, ?_, rfl⟩
  · have := natDegree_modByMonic_lt g hp (by intro h; rw [h] at hd; simp at hd)
    omega
  · rw [AdjoinRoot.mk_eq_mk]
    exact ⟨g /ₘ p, by have := modByMonic_add_div g p; linear_combination -this⟩

lemma duality_aux {p : A[X]} (hp : p.Monic) {m : ℕ} (hd : p.natDegree = m + 1) (y : AdjoinRoot p)
    (h : ∀ z, integral p hp (m + 1) (y * z) = 0) : y = 0 := by
  obtain ⟨g, hg, rfl, -⟩ := rep hp hd y
  by_contra hne
  have hg0 : g ≠ 0 := by rintro rfl; simp at hne
  have : Nontrivial A := nontrivial_iff.mp ⟨g, 0, hg0⟩
  have h1 := h (AdjoinRoot.mk p (X ^ (m - g.natDegree)))
  have h2 : (g * X ^ (m - g.natDegree)).natDegree = m := by
    rw [natDegree_mul_X_pow _ hg0]; omega
  rw [← map_mul, integral_mk, (modByMonic_eq_self_iff hp).mpr, Nat.add_sub_cancel] at h1
  · have h3 : (g * X ^ (m - g.natDegree)).coeff m = g.leadingCoeff := by
      rw [coeff_mul_X_pow', if_pos (by omega)]
      congr 1; omega
    rw [h3] at h1
    exact hg0 (leadingCoeff_eq_zero.mp h1)
  · refine degree_lt_degree ?_
    omega

end Bundle

lemma split_coeff {A : Type} [CommRing A] [Algebra (ZMod 2) A] (𝒜 : ℕ → Submodule (ZMod 2) A)
    [GradedAlgebra 𝒜] {ι : Type} (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 1) (s : Finset ι) :
    (∀ i ≤ s.card, (∏ i ∈ s, (X + C (x i))).coeff (s.card - i) ∈ 𝒜 i) ∧
      ∀ j, s.card < j → (∏ i ∈ s, (X + C (x i))).coeff j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro i hi
      simp only [Finset.card_empty, nonpos_iff_eq_zero] at hi
      subst hi
      simpa using SetLike.one_mem_graded 𝒜
    · intro j hj
      simp only [Finset.card_empty] at hj
      simp [coeff_one, hj.ne']
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    generalize ∏ i ∈ s, (X + C (x i)) = q at ih1 ih2
    generalize s.card = c at ih1 ih2
    have hs : ∀ j, ((X + C (x a)) * q).coeff (j + 1) = q.coeff j + x a * q.coeff (j + 1) := by
      intro j
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    constructor
    · intro i hi
      rcases Nat.lt_or_ge c i with h | h
      · have : i = c + 1 := by omega
        subst this
        rw [Nat.sub_self, add_mul, coeff_add, mul_coeff_zero, coeff_X_zero, zero_mul, zero_add,
          coeff_C_mul, add_comm c 1]
        have := ih1 c le_rfl
        rw [Nat.sub_self] at this
        exact SetLike.mul_mem_graded (hx a) this
      · rw [show c + 1 - i = (c - i) + 1 by omega, hs]
        refine add_mem (ih1 i h) ?_
        rcases i with _ | i
        · rw [ih2 _ (by omega), mul_zero]; exact zero_mem _
        · rw [show c - (i + 1) + 1 = c - i by omega, add_comm i 1]
          exact SetLike.mul_mem_graded (hx a) (ih1 i (by omega))
    · intro j hj
      rcases j with _ | j
      · omega
      · rw [hs, ih2 j (by omega), ih2 (j + 1) (by omega)]; simp

lemma split_sw (A : Type) [CommRing A] [Nontrivial A] [Algebra (ZMod 2) A] (𝒜 : ℕ → Submodule (ZMod 2) A)
    [GradedAlgebra 𝒜] (Sq : A →+* A) (k : ℕ) (x : Fin k → A)
    (hx : ∀ i, x i ∈ 𝒜 1 ∧ Sq (x i) = x i + x i ^ 2) :
    IsSWPolynomial 𝒜 Sq k (∏ i, (X + C (x i))) := by
  have hm : (∏ i, (X + C (x i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have h2 : (2 : A[X]) = 0 := two_zero A[X]
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]; simp
  · have := (split_coeff 𝒜 x (fun i => (hx i).1) Finset.univ).1
    simpa using this
  · rw [Polynomial.map_prod, prod_comp, prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.map_add, map_X, map_C, (hx i).2, add_comp, X_comp, C_comp, C_add, C_pow, pow_comp]
    linear_combination (- X * C (x i)) * h2

end OMA.P407936

open Polynomial OMA.P407936 in
theorem OMA.solution : type_of% @OMA.S_mo_407936.main := by
  refine ⟨?_, fun A _ _ _ 𝒜 _ Sq k x hx => split_sw A 𝒜 Sq k x hx⟩
  intro A _ _ _ 𝒜 _ n B k p hk hp
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hd := hp.natDegree
  have hm := hp.monic
  have hA : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim p 0] at hd
    simp at hd
  have hA2 : (2 : A) = 0 := two_zero A
  obtain ⟨-, hW⟩ := root_nilp B hk hp
  have hev : ∀ g : A[X], eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p + AdjoinRoot.root p ^ 2) g =
      AdjoinRoot.mk p (g.comp (X + X ^ 2)) := by
    intro g
    rw [← AdjoinRoot.aeval_eq, aeval_comp, aeval_def]
    simp [AdjoinRoot.algebraMap_eq]
  have hlift : eval₂ ((AdjoinRoot.of p).comp B.Sq) (AdjoinRoot.root p + AdjoinRoot.root p ^ 2) p = 0 := by
    rw [← eval₂_map, hev, hp.wu, map_mul, AdjoinRoot.mk_self, zero_mul]
  let S : AdjoinRoot p →+* AdjoinRoot p := AdjoinRoot.lift _ _ hlift
  have hS : ∀ g : A[X], S (AdjoinRoot.mk p g) = AdjoinRoot.mk p ((g.map B.Sq).comp (X + X ^ 2)) := by
    intro g
    rw [← hev, eval₂_map]
    exact AdjoinRoot.lift_mk hlift g
  let I := integral p hm (m + 1)
  have hcop : IsCoprime p (p.comp (X + 1)) := by
    obtain ⟨u, hu⟩ := hW.exists_left_inv
    obtain ⟨U, rfl⟩ := AdjoinRoot.mk_surjective u
    rw [fiberClass, ← map_mul, ← map_one (AdjoinRoot.mk p), AdjoinRoot.mk_eq_mk] at hu
    obtain ⟨q, hq⟩ := hu
    exact ⟨-q, U, by linear_combination hq⟩
  -- the Riemann-Roch formula
  have RR : ∀ y z, S y = fiberClass p * z → B.Sq (I y) = I z := by
    intro y z h
    obtain ⟨g, hg, rfl, hIg⟩ := rep hm hd y
    obtain ⟨r, hr, rfl, hIr⟩ := rep hm hd z
    change B.Sq (integral p hm (m + 1) _) = integral p hm (m + 1) _
    rw [hIg, hIr, ← coeff_map]
    refine (key hA2 p m hm hd hcop _ r (natDegree_map_le.trans hg) hr ?_).symm
    rw [hS, fiberClass, ← map_mul, AdjoinRoot.mk_eq_mk] at h
    have := (dvd_neg.mpr h)
    convert this using 1; ring
  have dualI : ∀ y, (∀ z, I (y * z) = 0) → y = 0 := duality_aux hm hd
  have dual : ∀ y, (∀ z, B.μ (I (y * z)) = 0) → y = 0 := by
    intro y hy
    refine dualI y fun z => B.duality _ fun b => ?_
    have := hy (b • z)
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm] at this
    exact this
  have injS : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine dualI y fun z => sq_injective B ?_
    rw [RR (y * z) 0 (by rw [map_mul, hy, zero_mul, mul_zero]), map_zero, map_zero]
  have surS : Function.Surjective S := by
    have : Finite A := Module.finite_of_finite (ZMod 2)
    have : Module.Finite A (AdjoinRoot p) := hm.finite_adjoinRoot
    have : Finite (AdjoinRoot p) := Module.finite_of_finite A
    exact Finite.injective_iff_surjective.mp injS
  obtain ⟨vB, hvB⟩ := wu_exists B
  obtain ⟨u, hu⟩ := surS (fiberClass p)
  have hv : IsWuClass S (fun y => B.μ (I y)) (AdjoinRoot.of p vB * u) := by
    intro y
    have h1 : AdjoinRoot.of p vB * u * y = vB • (u * y) := by
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_assoc]
    dsimp only
    rw [h1, map_smul, smul_eq_mul, ← hvB, RR (u * y) (S y) (by rw [map_mul, hu])]
  refine ⟨S, I, ?_, ?_, ?_, RR, hW, dual, vB, AdjoinRoot.of p vB * u, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; exact AdjoinRoot.lift_of hlift
  · exact AdjoinRoot.lift_root hlift
  · intro j hj
    rw [← AdjoinRoot.mk_X, ← map_pow]
    change integral p hm (m + 1) _ = _
    rw [integral_mk, (modByMonic_eq_self_iff hm).mpr, Nat.add_sub_cancel, coeff_X_pow]
    · simp only [Nat.add_right_cancel_iff, eq_comm]
    · refine degree_lt_degree ?_
      rw [natDegree_X_pow, hd]; exact hj
  · intro v'
    constructor
    · intro h
      refine sub_eq_zero.mp (B.duality _ fun b => ?_)
      rw [sub_mul, map_sub, ← h b, ← hvB b, sub_self]
    · rintro rfl; exact hvB
  · intro v'
    constructor
    · intro h
      refine sub_eq_zero.mp (dual _ fun b => ?_)
      have h1 := h b
      have h2 := hv b
      dsimp only at h1 h2
      rw [sub_mul, map_sub, map_sub, ← h1, ← h2, sub_self]
    · rintro rfl; exact hv
  · exact ⟨u, hu, fun u' hu' => injS (hu'.trans hu.symm)⟩
  · intro u' hu'
    rw [injS (hu'.trans hu.symm)]
  · rw [map_mul, hu]
    congr 1
    exact AdjoinRoot.lift_of hlift
