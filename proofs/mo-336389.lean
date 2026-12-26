import OMAStatements.S_mo_336389

open Polynomial OMA.S_mo_336389

lemma norm_eq {K : Type} [Field K] {f : K[X]} (h : Coord f) :
    QuadraticAlgebra.norm h = h.re ^ 2 - f * h.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma deg_norm {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (ho : Odd f.natDegree) (a b : K[X])
    (hb : b ≠ 0) : a ^ 2 - f * b ^ 2 ≠ 0 ∧
      ((a ^ 2 - f * b ^ 2).natDegree = 2 * a.natDegree ∨
        (a ^ 2 - f * b ^ 2).natDegree = f.natDegree + 2 * b.natDegree) ∧
      f.natDegree ≤ (a ^ 2 - f * b ^ 2).natDegree := by
  have hf0 : f ≠ 0 := hm.ne_zero
  have hd : (f * b ^ 2).natDegree = f.natDegree + 2 * b.natDegree := by
    rw [natDegree_mul hf0 (pow_ne_zero 2 hb), natDegree_pow]
  have ha : (a ^ 2).natDegree = 2 * a.natDegree := natDegree_pow a 2
  obtain ⟨k, hk⟩ := ho
  rcases lt_trichotomy (a ^ 2).natDegree (f * b ^ 2).natDegree with h | h | h
  · have e := natDegree_sub_eq_right_of_natDegree_lt h
    refine ⟨fun h0 => ?_, Or.inr (e.trans hd), by omega⟩
    rw [h0, natDegree_zero] at e
    omega
  · omega
  · have e := natDegree_sub_eq_left_of_natDegree_lt h
    refine ⟨fun h0 => ?_, Or.inl (e.trans ha), by omega⟩
    rw [h0, natDegree_zero] at e
    omega

lemma norm_ne {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (ho : Odd f.natDegree) (h : Coord f)
    (h0 : h ≠ 0) : QuadraticAlgebra.norm h ≠ 0 := by
  rw [norm_eq]
  by_cases hb : h.im = 0
  · have : h.re ≠ 0 := fun ha => h0 (QuadraticAlgebra.ext ha hb)
    rw [hb]
    simpa using this
  · exact (deg_norm hm ho _ _ hb).1

lemma coord_domain {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (ho : Odd f.natDegree) :
    IsDomain (Coord f) := by
  have : NoZeroDivisors (Coord f) := ⟨fun {a b} hab => by
    by_contra hne
    rw [not_or] at hne
    have := congrArg QuadraticAlgebra.norm hab
    rw [map_mul, QuadraticAlgebra.norm_zero] at this
    exact mul_ne_zero (norm_ne hm ho a hne.1) (norm_ne hm ho b hne.2) this⟩
  have : Nontrivial (Coord f) := ⟨0, 1, fun h => by
    have := congrArg QuadraticAlgebra.re h
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.re_one] at this
    exact zero_ne_one this⟩
  exact NoZeroDivisors.to_isDomain _

lemma genus_formula {K : Type} [Field K] {f : K[X]} (hm : f.Monic) {g : ℕ}
    (hd : f.natDegree = 2 * g + 1) : genus f = g := by
  have ho : Odd f.natDegree := ⟨g, hd⟩
  have : {n : ℕ | ∀ h : Coord f, h ≠ 0 → poleOrder h ≠ n} =
      ((Finset.range g).image fun k => 2 * k + 1 : Finset ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro H
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exfalso
        refine H (⟨X ^ k, 0⟩ : Coord f) (fun h => ?_) ?_
        · exact pow_ne_zero k X_ne_zero (congrArg QuadraticAlgebra.re h)
        · rw [poleOrder, norm_eq]
          simp [← pow_mul, mul_comm]
      · refine ⟨k, ?_, rfl⟩
        by_contra hk
        refine H (⟨0, X ^ (k - g)⟩ : Coord f) (fun h => ?_) ?_
        · exact pow_ne_zero _ X_ne_zero (congrArg QuadraticAlgebra.im h)
        · rw [poleOrder, norm_eq]
          have : (0 : K[X]) ^ 2 - f * (X ^ (k - g)) ^ 2 = -(f * (X ^ (k - g)) ^ 2) := by ring
          rw [this, natDegree_neg, natDegree_mul hm.ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
            natDegree_pow, natDegree_X_pow, hd]
          omega
    · rintro ⟨k, hk, rfl⟩ h h0 e
      rw [poleOrder, norm_eq] at e
      by_cases hb : h.im = 0
      · rw [hb] at e
        have : (h.re ^ 2 - f * 0 ^ 2).natDegree = 2 * h.re.natDegree := by
          rw [show h.re ^ 2 - f * 0 ^ 2 = h.re ^ 2 by ring, natDegree_pow]
        omega
      · have := (deg_norm hm ho h.re h.im hb).2.2
        omega
  rw [genus, this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h => by
    have : 2 * a + 1 = 2 * b + 1 := h
    omega), Finset.card_range]

lemma smooth_iff {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (f : K[X]) :
    AffineSmooth f ↔ ∀ x : AlgebraicClosure K, aeval x f = 0 → aeval x (derivative f) ≠ 0 := by
  constructor
  · intro h x hx hd
    exact h x 0 (by rw [hx]; ring) ⟨mul_zero _, hd⟩
  · intro h x y hy ⟨h1, hd⟩
    have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
      have := (map_ne_zero (algebraMap K (AlgebraicClosure K))).2 h2
      rwa [map_ofNat] at this
    have : y = 0 := (mul_eq_zero.1 h1).resolve_left h2'
    refine h x ?_ hd
    rw [← hy, this]; ring

lemma comp_scale {K : Type} [Field K] (q : K[X]) (t : K) :
    (q.scaleRoots t).comp (C t * X) = C t ^ q.natDegree * q := by
  have := scaleRoots_eval₂_mul (p := q) (C : K →+* K[X]) X t
  rwa [eval₂_C_X] at this

theorem OMA.solution : type_of% @OMA.S_mo_336389.main := by
  classical
  intro K _ h2 p q g₁ g₂ hp hq
  let L := AlgebraicClosure K
  have sp := (smooth_iff h2 _).1 hp.smooth
  have sq := (smooth_iff h2 _).1 hq.smooth
  have mp : p.Monic := by
    have := hp.monic
    rwa [mul_comm, Monic, leadingCoeff_mul_X] at this
  have dp : p.natDegree = 2 * g₁ := by
    obtain ⟨k, hk⟩ := hp.odd
    have h := genus_formula hp.monic hk
    rw [hp.genus_eq] at h
    rw [natDegree_X_mul mp.ne_zero] at hk
    omega
  have dq : q.natDegree = 2 * g₂ + 1 := by
    obtain ⟨k, hk⟩ := hq.odd
    have h := genus_formula hq.monic hk
    rw [hq.genus_eq] at h
    omega
  have p0 : p.coeff 0 ≠ 0 := by
    have := sp 0 (by simp)
    rw [derivative_mul, derivative_X] at this
    intro h
    apply this
    have e : aeval (0 : L) p = 0 := by
      rw [← coeff_zero_eq_aeval_zero', h, map_zero]
    rw [map_add, map_mul, map_mul, e]
    simp
  refine ⟨?_, ?_, ?_, ?_, p0⟩
  · let R : Set L := insert 0 ((fun z : L × L => z.1 / z.2) ''
      ((p.aroots L).toFinset ×ˢ (q.aroots L).toFinset : Finset (L × L)))
    have hR : R.Finite := ((Finset.finite_toSet _).image _).insert 0
    refine (hR.preimage (f := algebraMap K L) (algebraMap K L).injective.injOn).subset fun t ht => ?_
    by_contra hn
    apply ht
    have hn' : algebraMap K L t ∉ R := hn
    have t0 : algebraMap K L t ≠ 0 := fun h => hn' (h ▸ Set.mem_insert _ _)
    have sep : ∀ a b : L, aeval a p = 0 → aeval b q = 0 → a ≠ algebraMap K L t * b := by
      intro a b ha hb hab
      have a0 : a ≠ 0 := by
        rintro rfl
        rw [← coeff_zero_eq_aeval_zero'] at ha
        exact p0 ((map_eq_zero _).1 ha)
      have b0 : b ≠ 0 := by rintro rfl; exact a0 (by rw [hab, mul_zero])
      refine hn' (Set.mem_insert_of_mem _ ⟨(a, b), ?_, ?_⟩)
      · rw [Finset.mem_coe, Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_toFinset,
          mem_aroots, mem_aroots]
        exact ⟨⟨mp.ne_zero, ha⟩, hq.monic.ne_zero, hb⟩
      · show a / b = _
        rw [hab, mul_div_assoc, div_self b0, mul_one]
    have mF : (connectedSum p q t).Monic := mp.mul ((monic_scaleRoots_iff t).2 hq.monic)
    have dF : (connectedSum p q t).natDegree = 2 * (g₁ + g₂) + 1 := by
      rw [connectedSum, mp.natDegree_mul ((monic_scaleRoots_iff t).2 hq.monic), natDegree_scaleRoots,
        dp, dq]
      ring
    refine ⟨mF, ⟨_, dF⟩, ?_, coord_domain (mF.map _) ⟨g₁ + g₂, ?_⟩, genus_formula mF dF⟩
    swap
    · rw [natDegree_map, dF]
    rw [smooth_iff h2]
    -- values of the rescaled second factor
    have ev : ∀ (r : K[X]) (u : L), aeval u (r.comp (C t * X)) = aeval (algebraMap K L t * u) r := by
      intro r u
      rw [aeval_comp]
      simp
    have sc : ∀ u : L, aeval (algebraMap K L t * u) (q.scaleRoots t) =
        algebraMap K L t ^ q.natDegree * aeval u q := by
      intro u
      rw [← ev, comp_scale]
      simp
    have sd : ∀ u : L, algebraMap K L t * aeval (algebraMap K L t * u) (derivative (q.scaleRoots t)) =
        algebraMap K L t ^ q.natDegree * aeval u (derivative q) := by
      intro u
      have h := congrArg (fun r => aeval u (derivative r)) (comp_scale q t)
      simp only [derivative_comp, ← C_pow, derivative_C_mul, derivative_X, mul_one] at h
      rw [map_mul, map_mul, ev, aeval_C, aeval_C, map_pow] at h
      exact h
    intro x hx hd
    have hxu : x = algebraMap K L t * (x / algebraMap K L t) := by field_simp
    rw [connectedSum, derivative_mul, map_add, map_mul, map_mul] at hd
    rw [connectedSum, map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · rw [h, zero_mul, add_zero] at hd
      rcases mul_eq_zero.1 hd with h' | h'
      · refine sp x (by simp [h]) ?_
        rw [derivative_mul, derivative_X, map_add, map_mul, map_mul, h, h']
        simp
      · rw [hxu, sc] at h'
        exact sep x _ h ((mul_eq_zero.1 h').resolve_left (pow_ne_zero _ t0)) hxu
    · have hq0 : aeval (x / algebraMap K L t) q = 0 := by
        have h' := h
        rw [hxu, sc] at h'
        exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ t0)
      rw [h, mul_zero, zero_add] at hd
      rcases mul_eq_zero.1 hd with h' | h'
      · exact sep x _ h' hq0 hxu
      · refine sq _ hq0 ?_
        have h3 := sd (x / algebraMap K L t)
        rw [← hxu, h', mul_zero] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ t0)
  · rw [connectedSum, scaleRoots_zero, hq.monic.leadingCoeff, one_smul, dq]
    ring
  · intro s
    rw [connectedSum, mul_comp, comp_scale, dq, ← C_pow, ← C_pow, ← pow_mul, ← pow_mul,
      show 2 * (2 * g₂ + 1) = (2 * g₂ + 1) * 2 by ring]
    ring
  · congr 1
    rw [zero_pow two_ne_zero, C_0, zero_mul, ← C_0, comp_C, coeff_zero_eq_eval_zero]
